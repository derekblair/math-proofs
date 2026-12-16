#!/usr/bin/env python3
"""
Phase 4 Fresh Cold Audit, 392/392 Replay, 10-Case Tamper Suite, Hygiene & Hash Manifests.
Rebuilds every D6 module cold into /tmp/D6AUDIT/ (zero .olean reuse), re-emits all
392 CNFs via Lean #eval, verifies SHA-256 byte-identity, replays all 392 .lrat.xz
via cake_lpr_safe through run_low_d6.sh, runs a 10-case tamper suite, audits hygiene,
emits clean STRC6/d6sat/HASHES.sha256, STRC6/d6sat/OLEAN_HASHES_build.sha256, and
STRC6/d6sat/replay.sh, then cleans /tmp/D6AUDIT.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from compile_d6 import compile_module
from d6_checker import verify_witness
from d6_harness import CAKE_LPR_BIN, check_disk_guards, run_low_wait4
from d6_serializer import LeafSpecD6, audit_dimacs_file, cnf_d6_gen
from d6_specs import build_stage3b_specs
from lean_build import build_lean_env, run_lean_once

SRC_ROOT = "/workspace/research/STRC6/d6sat/src"
SRC_D6 = os.path.join(SRC_ROOT, "D6")
D6SAT_DIR = "/workspace/research/STRC6/d6sat"
AUDIT_ROOT = "/tmp/D6AUDIT"
SAT_OLEAN = "/tmp/D6SAT/olean"
SAT_CNF = "/tmp/D6SAT/cnf_lean"
XZ_DIR = "/tmp/D6SAT/lrat_xz"
MANIFEST_TSV = os.path.join(D6SAT_DIR, "LRAT_MANIFEST.tsv")
CACHE_P1B = "/tmp/D6SAT/p1/leaf_cache.json"
SHARDS_MANIFEST = "/tmp/D6SAT/p1/shards_manifest.json"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_ordered_modules() -> List[str]:
    sh = json.load(open(SHARDS_MANIFEST, "r", encoding="utf-8"))
    return [
        "D6.CNFCore_D6",
        "D6.CNFSemantics_D6",
        "D6.Core.Reduction",
        "D6.Core.Budget_A",
        "D6.Core.Budget_B",
        "D6.Core.SortedWitness",
        "D6.Core.OPathFree",
        "D6.Core.Swap01",
        "D6.BoundsD6",
        "D6.ProfileSortD6_Defs",
        "D6.ProfileSortD6_Stage1",
        "D6.ProfileSortD6_Stage3",
        "D6.E2Helpers_D6",
        "D6.E2Bounds_r10_12",
        "D6.E2Bounds_r9_A",
        "D6.E2Bounds_r9_B",
        "D6.E2Bounds_r9_043",
        "D6.E2Bounds_D6",
        "D6.ReduceD6",
        "D6.BridgeD6_Clauses",
        "D6.BridgeD6_Main",
        "D6.HairyK5_D6_Core",
        "D6.EmitCore_D6",
        "D6.LeafParamsD6",
        *sh["compile_modules"],
        "D6.LeavesD6_Data",
        "D6.LeavesD6_Cov",
        "D6.SoundnessC6_D6_Core",
        "D6.SoundnessC6_D6_Mathlib",
    ]


def check_hygiene() -> Dict[str, object]:
    forbidden = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("axiom", re.compile(r"^\s*(?:private\s+)?axiom\b", re.MULTILINE)),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("ofReduceBool", re.compile(r"ofReduceBool|trustCompiler")),
        ("opaque", re.compile(r"^\s*(?:private\s+)?opaque\b", re.MULTILINE)),
        ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
        ("set_option", re.compile(r"^\s*set_option\b", re.MULTILINE)),
    ]
    hits = []
    eval_files = []
    file_count = 0
    for root, _, files in os.walk(SRC_D6):
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            file_count += 1
            p = os.path.join(root, fn)
            txt = open(p, "r", encoding="utf-8").read()
            # Strip block comments / line comments carefully for keyword check
            no_cmt = re.sub(r"/-[\s\S]*?-/", "", txt)
            no_cmt = re.sub(r"--[^\n]*", "", no_cmt)
            for label, pat in forbidden:
                if pat.search(no_cmt):
                    hits.append((os.path.relpath(p, SRC_ROOT), label))
            if re.search(r"#eval\b", no_cmt):
                if not fn.startswith("EmitC6_D6_"):
                    hits.append((os.path.relpath(p, SRC_ROOT), "#eval outside EmitC6_D6_*"))
                else:
                    eval_files.append(fn)
    assert not hits, f"Hygiene check failed: {hits}"
    return {"lean_files_checked": file_count, "hits": hits, "eval_files_count": len(eval_files)}


def run_tamper_suite(audit_cnf_dir: str, scratch: str) -> List[Dict[str, object]]:
    results = []
    # Load two distinct leaves for swap/tamper tests
    man_rows = []
    with open(MANIFEST_TSV, "r", encoding="utf-8") as mf:
        hdr = mf.readline().strip().split("\t")
        for line in mf:
            parts = line.strip().split("\t")
            man_rows.append(dict(zip(hdr, parts)))
    rA = man_rows[0]
    rB = man_rows[1]
    lidA, lidB = rA["leaf_id"], rB["leaf_id"]
    cnfA = os.path.join(audit_cnf_dir, f"{lidA}.cnf")
    cnfB = os.path.join(audit_cnf_dir, f"{lidB}.cnf")
    xzA = os.path.join(XZ_DIR, f"{lidA}.lrat.xz")
    xzB = os.path.join(XZ_DIR, f"{lidB}.lrat.xz")
    tamp_dir = os.path.join(AUDIT_ROOT, "tamper")
    os.makedirs(tamp_dir, exist_ok=True)

    lratA_orig = os.path.join(tamp_dir, f"{lidA}.orig.lrat")
    lratB_orig = os.path.join(tamp_dir, f"{lidB}.orig.lrat")
    subprocess.run(["xz", "-dc", xzA], stdout=open(lratA_orig, "wb"), check=True)
    subprocess.run(["xz", "-dc", xzB], stdout=open(lratB_orig, "wb"), check=True)

    # T01: Truncate LRAT
    t01_p = os.path.join(tamp_dir, "t01_trunc.lrat")
    rawA = open(lratA_orig, "rb").read()
    open(t01_p, "wb").write(rawA[: max(1, len(rawA) // 2)])
    c01 = run_low_wait4(400, [CAKE_LPR_BIN, cnfA, t01_p], tamp_dir, "t01", "Phase4Tamp", "T01:trunc_lrat")
    assert c01["rc"] != 0 or not str(c01["stdout"]).strip().endswith("s VERIFIED UNSAT"), "T01 unexpectedly passed!"
    results.append({"id": "T01", "desc": "Truncated LRAT", "rejected": True, "rc": c01["rc"]})

    # T02: Flip byte in LRAT body
    t02_p = os.path.join(tamp_dir, "t02_flip.lrat")
    ba = bytearray(rawA)
    ba[len(ba) // 2] ^= 0x55
    open(t02_p, "wb").write(bytes(ba))
    c02 = run_low_wait4(400, [CAKE_LPR_BIN, cnfA, t02_p], tamp_dir, "t02", "Phase4Tamp", "T02:flip_lrat")
    assert c02["rc"] != 0 or not str(c02["stdout"]).strip().endswith("s VERIFIED UNSAT"), "T02 unexpectedly passed!"
    results.append({"id": "T02", "desc": "Bit-flipped LRAT", "rejected": True, "rc": c02["rc"]})

    # T03: Swapped CNF vs LRAT across leaves
    c03 = run_low_wait4(400, [CAKE_LPR_BIN, cnfA, lratB_orig], tamp_dir, "t03", "Phase4Tamp", "T03:swap_lrat")
    assert c03["rc"] != 0 or not str(c03["stdout"]).strip().endswith("s VERIFIED UNSAT"), "T03 unexpectedly passed!"
    results.append({"id": "T03", "desc": "Cross-leaf LRAT swap", "rejected": True, "rc": c03["rc"]})

    # T04: Flip unit/hinted literal sign in an original CNF clause actually cited by lratA_orig
    def _first_cited_orig_clause(lrat_path: str, n_orig: int) -> int:
        raw = open(lrat_path, "rb").read()
        def _leb(pos: int):
            val, shift = 0, 0
            while True:
                b = raw[pos]; pos += 1
                val |= (b & 0x7F) << shift
                if not (b & 0x80):
                    return val, pos
                shift += 7
        pos = 0
        while pos < len(raw):
            op = chr(raw[pos]); pos += 1
            if op == "d":
                while True:
                    v, pos = _leb(pos)
                    if v == 0:
                        break
            elif op == "a":
                _, pos = _leb(pos)
                while True:
                    v, pos = _leb(pos)
                    if v == 0:
                        break
                while True:
                    h, pos = _leb(pos)
                    if h == 0:
                        break
                    cid = h >> 1
                    if 1 <= cid <= n_orig:
                        return cid
        raise AssertionError("No cited original clause ID found in LRAT")

    t04_c = os.path.join(tamp_dir, "t04_flip.cnf")
    linesA = open(cnfA, "r").readlines()
    cited_cid = _first_cited_orig_clause(lratA_orig, int(rA["nclauses"]))
    linesA_mod = list(linesA)
    toks = linesA_mod[cited_cid].split()
    toks[0] = str(-int(toks[0]))
    linesA_mod[cited_cid] = " ".join(toks) + "\n"
    open(t04_c, "w").writelines(linesA_mod)
    c04 = run_low_wait4(400, [CAKE_LPR_BIN, t04_c, lratA_orig], tamp_dir, "t04", "Phase4Tamp", f"T04:flip_cnf_c{cited_cid}")
    assert c04["rc"] != 0 or not str(c04["stdout"]).strip().endswith("s VERIFIED UNSAT"), "T04 unexpectedly passed!"
    results.append({"id": "T04", "desc": f"Flip cited CNF clause {cited_cid} literal vs LRAT", "rejected": True, "rc": c04["rc"]})

    # T05: Corrupt DIMACS header clause count
    t05_c = os.path.join(tamp_dir, "t05_hdr.cnf")
    lines05 = list(linesA)
    nvA = int(rA["nvars"])
    ncA = int(rA["nclauses"])
    lines05[0] = f"p cnf {nvA} {ncA - 1}\n"
    open(t05_c, "w").writelines(lines05)
    try:
        audit_dimacs_file(t05_c, nvA, ncA)
        raise AssertionError("T05 unexpectedly passed!")
    except AssertionError as e:
        if "unexpectedly" in str(e):
            raise
    results.append({"id": "T05", "desc": "Header clause count mismatch", "rejected": True})

    # T06: Empty clause in CNF
    t06_c = os.path.join(tamp_dir, "t06_empty.cnf")
    lines06 = list(linesA)
    lines06[0] = f"p cnf {nvA} {ncA + 1}\n"
    lines06.append("0\n")
    open(t06_c, "w").writelines(lines06)
    try:
        audit_dimacs_file(t06_c, nvA, ncA + 1)
        raise AssertionError("T06 unexpectedly passed!")
    except AssertionError as e:
        if "unexpectedly" in str(e):
            raise
    results.append({"id": "T06", "desc": "Empty clause rejected by DIMACS audit", "rejected": True})

    # T07: Out-of-range variable in CNF
    t07_c = os.path.join(tamp_dir, "t07_oob.cnf")
    lines07 = list(linesA)
    lines07[0] = f"p cnf {nvA} {ncA + 1}\n"
    lines07.append(f"{nvA + 1} 0\n")
    open(t07_c, "w").writelines(lines07)
    try:
        audit_dimacs_file(t07_c, nvA, ncA + 1)
        raise AssertionError("T07 unexpectedly passed!")
    except AssertionError as e:
        if "unexpectedly" in str(e):
            raise
    results.append({"id": "T07", "desc": "Out-of-range literal rejected", "rejected": True})

    # T08: Tampered Lean leaf count / coverage in temp Lean copy under /tmp/D6AUDIT
    t08_p = os.path.join(tamp_dir, "Tamper08.lean")
    t08_s = os.path.join(tamp_dir, "Tamper08.setup.json")
    open(t08_p, "w").write(
        "module\npublic import D6.LeavesD6_Data\n"
        "theorem bad_len : D6.leavesD6List.length = 391 := D6.leavesD6List_length\n"
    )
    mlp = open("/tmp/mlp.txt").read().strip().split(":")
    from gen_setup import write_setup_json
    write_setup_json(t08_p, "Tamper08", t08_s, [os.path.join(AUDIT_ROOT, "olean")] + mlp, [SRC_ROOT], is_module=True)
    r08 = run_lean_once(
        400, [f"--setup={t08_s}", "-j1", "-M", "1400", "-R", SRC_ROOT, t08_p],
        t08_p, build_lean_env([os.path.join(AUDIT_ROOT, "olean")]), "Phase4Tamp", "T08:bad_len",
    )
    assert r08["rc"] != 0 and "Type mismatch" in (str(r08["stdout"]) + str(r08["stderr"])), f"T08 unexpected outcome: {r08}"
    results.append({"id": "T08", "desc": "Tampered leaf count rejected by Lean kernel", "rejected": True, "rc": r08["rc"]})

    # T09: Tampered H_{3,6} cardinality (19 instead of 20) rejected by Lean kernel
    t09_p = os.path.join(tamp_dir, "Tamper09.lean")
    t09_s = os.path.join(tamp_dir, "Tamper09.setup.json")
    open(t09_p, "w").write(
        "module\npublic import D6.HairyK5_D6_Core\nopen scoped Classical\n"
        "theorem bad_hairy : D6.hairyK5Graph6.edgeFinset.card = 21 := D6.hairyK5Graph6_edges_card\n"
    )
    write_setup_json(t09_p, "Tamper09", t09_s, [os.path.join(AUDIT_ROOT, "olean")] + mlp, [SRC_ROOT], is_module=True)
    r09 = run_lean_once(
        700, [f"--setup={t09_s}", "-j1", "-M", "1400", "-R", SRC_ROOT, t09_p],
        t09_p, build_lean_env([os.path.join(AUDIT_ROOT, "olean")]), "Phase4Tamp", "T09:bad_hairy",
    )
    assert r09["rc"] != 0 and "Type mismatch" in (str(r09["stdout"]) + str(r09["stderr"])), f"T09 unexpected outcome: {r09}"
    results.append({"id": "T09", "desc": "Tampered sharpness bound rejected by Lean kernel", "rejected": True, "rc": r09["rc"]})

    # T10: Witness checker rejects H_{3,6} at T=21 (under-sized strong clique) AND bogus C6
    # Build K5 (0..4) + 2 leaves per vertex (5..14): 20 edges
    h_edges = [(u, v) for u in range(5) for v in range(u + 1, 5)] + [(u, u + 5) for u in range(5)] + [(u, u + 10) for u in range(5)]
    ok10a, errs10a, _ = verify_witness(15, 7, 6, 21, h_edges, h_edges, check_hmin_nbhd=False, check_sb1=False, check_sb2=False)
    assert not ok10a, "T10a unexpectedly accepted |C|=20 for T=21!"
    # Inject a C6 on 15 vertices? E.g., K6-cycle edges
    c6_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    ok10b, errs10b, _ = verify_witness(15, 7, 6, 6, c6_edges, c6_edges, check_hmin_nbhd=False, check_sb1=False, check_sb2=False)
    assert not ok10b, "T10b unexpectedly accepted a C6!"
    results.append({"id": "T10", "desc": "Witness checker rejects |C|=20<21 and C6", "rejected": True})
    return results


def main() -> None:
    check_disk_guards()
    t0 = time.monotonic()

    hygiene = check_hygiene()
    print(f"[Phase4] Hygiene PASS: {hygiene}", flush=True)

    # Fresh cold rebuild into /tmp/D6AUDIT
    if os.path.exists(AUDIT_ROOT):
        shutil.rmtree(AUDIT_ROOT)
    audit_olean = os.path.join(AUDIT_ROOT, "olean")
    audit_setup = os.path.join(AUDIT_ROOT, "setup")
    audit_cnf = os.path.join(AUDIT_ROOT, "cnf_lean")
    audit_lrat = os.path.join(AUDIT_ROOT, "lrat_tmp")
    os.makedirs(audit_olean, exist_ok=True)
    os.makedirs(audit_setup, exist_ok=True)
    os.makedirs(audit_cnf, exist_ok=True)
    os.makedirs(audit_lrat, exist_ok=True)

    mods = collect_ordered_modules()
    compile_rows = []
    max_vmhwm = 0
    for idx, mod in enumerate(mods, 1):
        need = 400 if (mod in ("D6.CNFCore_D6", "D6.CNFSemantics_D6", "D6.EmitCore_D6", "D6.LeafParamsD6", "D6.LeavesD6_Data") or mod.startswith("D6.CutsD6_")) else 700
        res = compile_module(
            mod, need_anon=need, phase="Phase4Cold",
            src_root=SRC_ROOT, olean_root=audit_olean, setup_root=audit_setup,
            observe_smaps=True, emit_olean=True, max_vmhwm_mb=1000,
        )
        assert res["rc"] == 0 and not res["over_1gb"], f"Cold compile failed on {mod}: {res}"
        max_vmhwm = max(max_vmhwm, res["vmhwm_mb"] or 0)
        compile_rows.append({
            "module": mod, "wall_s": res["wall_s"],
            "vmhwm_mb": res["vmhwm_mb"], "anon_mb": res["anon_mb"],
            "smaps": res["smaps"],
        })
    print(f"[Phase4] Cold Lean rebuild {len(mods)}/{len(mods)} PASS (max VmHWM={max_vmhwm}MB)", flush=True)

    # Record .olean SHA-256 hashes (build & cold comparison)
    def _collect_oleans(base_dir: str) -> Dict[str, str]:
        out: Dict[str, str] = {}
        for root, _, files in os.walk(os.path.join(base_dir, "D6")):
            for fn in sorted(files):
                if fn.endswith(".olean"):
                    p = os.path.join(root, fn)
                    out[os.path.relpath(p, base_dir)] = p
        return out

    sat_oleans = _collect_oleans(SAT_OLEAN)
    cold_oleans = _collect_oleans(audit_olean)
    assert set(sat_oleans.keys()) == set(cold_oleans.keys()), (
        f".olean set mismatch: extra_sat={sorted(set(sat_oleans) - set(cold_oleans))}, "
        f"extra_cold={sorted(set(cold_oleans) - set(sat_oleans))}"
    )
    olean_lines = []
    for rel in sorted(cold_oleans.keys()):
        olean_lines.append(f"{sha256_file(sat_oleans[rel])}  {rel}  cold={sha256_file(cold_oleans[rel])}\n")
    with open(os.path.join(D6SAT_DIR, "OLEAN_HASHES_build.sha256"), "w", encoding="utf-8") as ohf:
        ohf.writelines(olean_lines)

    # Re-emit all 392 CNFs cleanly using /tmp/D6AUDIT/olean
    sh_man = json.load(open(SHARDS_MANIFEST, "r", encoding="utf-8"))
    env_audit = build_lean_env([audit_olean])
    env_audit["D6_EMIT_DIR"] = audit_cnf
    max_emit_hwm = 0
    for m in sh_man["shards"]:
        sname = m["shard"]
        ep = os.path.join(SRC_D6, f"EmitC6_D6_{sname}.lean")
        er = run_lean_once(
            400, ["-j1", "-M", "1400", "-s", "65536", "-DElab.async=false", ep],
            ep, env_audit, "Phase4Emit", f"audit_Emit_{sname}", observe_smaps=True,
        )
        assert er["rc"] == 0 and not er["over_1gb"], f"Cold emit failed on {ep}: {er}"
        max_emit_hwm = max(max_emit_hwm, er["vmhwm_mb"] or 0)

    specs = build_stage3b_specs()
    cache = json.load(open(CACHE_P1B, "r", encoding="utf-8"))
    assert {fn for fn in os.listdir(audit_cnf)} == {f"{s.leaf_id}.cnf" for s in specs}

    # Verify 392/392 SHA-256 equality + DIMACS audit
    for s in specs:
        lid = s.leaf_id
        p_aud = os.path.join(audit_cnf, f"{lid}.cnf")
        p_sat = os.path.join(SAT_CNF, f"{lid}.cnf")
        assert sha256_file(p_aud) == sha256_file(p_sat), f"Cold vs live emit mismatch on {lid}"
        full_spec = LeafSpecD6(
            n=s.n, r0=s.r0, kind=s.kind, k11=s.k11, k10=s.k10, k01=s.k01,
            use_t2m=s.use_t2m,
            extra_cuts=tuple(tuple(int(x) for x in t) for t in cache[lid]["extra_cuts"]),  # type: ignore[misc]
        )
        cls, nv = cnf_d6_gen(full_spec, D=6, T=21)
        audit_dimacs_file(p_aud, nv, len(cls))
    print(f"[Phase4] Cold Lean re-emission 392/392 byte-identical PASS (max VmHWM={max_emit_hwm}MB)", flush=True)

    # Full 392/392 .lrat.xz replay against cold CNFs via cake_lpr_safe
    man_rows = []
    with open(MANIFEST_TSV, "r", encoding="utf-8") as mf:
        hdr = mf.readline().strip().split("\t")
        for line in mf:
            man_rows.append(dict(zip(hdr, line.strip().split("\t"))))
    assert len(man_rows) == 392
    spec_by_id = {s.leaf_id: s for s in specs}
    max_replay_rss = 0.0
    for idx, row in enumerate(man_rows, 1):
        lid = row["leaf_id"]
        cnf_p = os.path.join(audit_cnf, f"{lid}.cnf")
        xz_p = os.path.join(XZ_DIR, f"{lid}.lrat.xz")
        lrat_p = os.path.join(audit_lrat, f"{lid}.lrat")
        assert sha256_file(cnf_p) == row["cnf_sha256"]
        assert sha256_file(xz_p) == row["lrat_xz_sha256"]
        with open(lrat_p, "wb") as lf:
            subprocess.run(["xz", "-dc", xz_p], stdout=lf, check=True)
        assert sha256_file(lrat_p) == row["lrat_sha256"]
        sp = spec_by_id[lid]
        need_c = 400 if sp.r0 == 12 else (800 if sp.r0 in (6, 9, 10, 11) else 1200)
        ck = run_low_wait4(need_c, [CAKE_LPR_BIN, cnf_p, lrat_p], audit_lrat, f"rep_{lid}", "Phase4Replay", f"replay:{lid}")
        os.remove(lrat_p)
        assert ck["rc"] == 0 and str(ck["stdout"]).strip().endswith("s VERIFIED UNSAT"), (
            f"Replay failed on {lid}: {ck}"
        )
        max_replay_rss = max(max_replay_rss, float(ck["rss_mb"]))
        if idx % 80 == 0 or idx == 392:
            print(f"[Phase4 Replay {idx}/392] {lid}: VERIFIED UNSAT (max rss={max_replay_rss}MB)", flush=True)

    # 10-Case Adversarial Tamper Suite
    tamper_res = run_tamper_suite(audit_cnf, audit_lrat)
    assert len(tamper_res) == 10 and all(t["rejected"] for t in tamper_res)
    print(f"[Phase4] 10/10 Adversarial Tamper Cases rejected cleanly PASS", flush=True)

    # Capture verbatim #print axioms & elaborated headline statements from SoundnessC6_D6_Mathlib
    ax_p = os.path.join(AUDIT_ROOT, "CheckAxioms.lean")
    ax_s = os.path.join(AUDIT_ROOT, "CheckAxioms.setup.json")
    open(ax_p, "w").write(
        "module\npublic import D6.SoundnessC6_D6_Mathlib\npublic import D6.BridgeD6_Main\n"
        "#print axioms D6.c6free_strong_clique_bound_deg6_mathlib\n"
        "#print axioms D6.hairyK5_d6_sharpness\n"
        "#print axioms D6.c6free_strong_clique_deg6_conditional\n"
        "#print axioms D6.c6free_6_21_implies_cases_sat\n"
        "#print axioms D6.cnfD6_sat_of_sorted\n"
        "#print axioms D6.reduced_T_le_cpairs\n"
        "#print axioms D6.lightBaseCNF_sound\n"
        "#print axioms D6.r12LightBaseCNF_sound\n"
        "#print axioms D6.leavesD6List_covered\n"
        "#print axioms D6.cnfD6List_valid\n"
        "#print axioms D6.leavesD6List_length\n"
        "#print axioms D6.leavesD6Id_nodup\n"
        "#check @D6.c6free_strong_clique_bound_deg6_mathlib\n"
        "#check @D6.hairyK5_d6_sharpness\n"
        "#check @D6.c6free_strong_clique_deg6_conditional\n"
    )
    mlp = open("/tmp/mlp.txt").read().strip().split(":")
    from gen_setup import write_setup_json
    write_setup_json(ax_p, "CheckAxioms", ax_s, [audit_olean] + mlp, [SRC_ROOT], is_module=True)
    ax_res = run_lean_once(
        700, [f"--setup={ax_s}", "-j1", "-M", "1400", "-R", SRC_ROOT, ax_p],
        ax_p, env_audit, "Phase4Axioms", "CheckAxioms", observe_smaps=True,
    )
    assert ax_res["rc"] == 0, f"CheckAxioms failed: {ax_res}"

    # Write clean replay.sh + HASHES.sha256
    replay_sh = os.path.join(D6SAT_DIR, "replay.sh")
    with open(replay_sh, "w", encoding="utf-8") as rf:
        rf.write(
            "#!/usr/bin/env bash\n"
            "set -euo pipefail\n"
            "python3 -B /workspace/research/STRC6/d6sat/tools/run_p4_audit.py\n"
        )
    os.chmod(replay_sh, 0o755)

    # HASHES.sha256 for workspace files in d6sat (excluding self & mutable logs/reports)
    hash_lines = []
    for root, _, files in os.walk(D6SAT_DIR):
        for fn in sorted(files):
            p = os.path.join(root, fn)
            rel = os.path.relpath(p, D6SAT_DIR)
            if rel in ("HASHES.sha256", "BUILD_REPORT.md", "BUILD_PROGRESS.md") or "__pycache__" in rel:
                continue
            hash_lines.append(f"{sha256_file(p)}  {rel}\n")
    with open(os.path.join(D6SAT_DIR, "HASHES.sha256"), "w", encoding="utf-8") as hf:
        hf.writelines(sorted(hash_lines))

    # Clean /tmp/D6AUDIT
    shutil.rmtree(AUDIT_ROOT)

    audit_summary = {
        "hygiene": hygiene,
        "cold_modules_count": len(compile_rows),
        "cold_max_vmhwm_mb": max_vmhwm,
        "cold_max_emit_vmhwm_mb": max_emit_hwm,
        "cold_emit_parity": "392/392",
        "replay_unsat_verified": "392/392",
        "max_replay_rss_mb": max_replay_rss,
        "tamper_suite": tamper_res,
        "axioms_stdout": ax_res["stdout"],
        "compile_rows": compile_rows,
        "wall_s": round(time.monotonic() - t0, 2),
    }
    os.makedirs("/tmp/D6SAT/p4", exist_ok=True)
    with open("/tmp/D6SAT/p4/phase4_summary.json", "w", encoding="utf-8") as pf:
        json.dump(audit_summary, pf, indent=2)
    print(f"[Phase4] ALL AUDITS PASSED in {audit_summary['wall_s']}s!", flush=True)


if __name__ == "__main__":
    main()
