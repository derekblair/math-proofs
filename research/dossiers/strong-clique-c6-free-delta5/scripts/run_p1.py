#!/usr/bin/env python3
"""
Phase 1 Runner for D5 batch (Δ = 5, T = 16, 59 open cells -> 180 leaves):
1. Checks (19..21, 7) with use_t2a=False vs fallback True, freezes 180-leaf inventory.
2. Runs sequential hardest-first CEGAR + drat-trim extraCuts pruning via run_low_d5.sh 2500.
   Resumes cleanly from /tmp/D5BATCH/p1/leaf_cache.json; STOPS IMMEDIATELY on SAT_STOP (T=16).
3. Emits modular Lean cut data modules STRC6/d5_batch/CutsD5_r{5,6,7,8,9,10}.lean.
4. Verifies Lean EmitC6_D5.lean streaming emission (all 180 CNFs) is 100% SHA-256 byte-identical
   to Python d5_serializer.py and passes audit_dimacs_file; saves lean_cnf_sha256.txt manifest.
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
import time
from typing import Dict, List, Sequence, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d5_batch")
sys.path.insert(0, "/workspace/research/STRC6/d5_batch/reenc")

from d5_serializer import (
    LeafSpec,
    audit_dimacs_file,
    cnf_d5_gen,
    write_dimacs_stream,
)
from d5_harness import (
    append_result,
    cegar_and_prune_leaf,
    check_disk_guards,
    run_low_wait4,
    sha256_file,
)

P1_DIR = "/tmp/D5BATCH/p1"
CACHE_PATH = os.path.join(P1_DIR, "leaf_cache.json")
FROZEN_PATH = os.path.join(P1_DIR, "frozen_specs.json")
CNF_LEAN_DIR = "/tmp/D5BATCH/cnf_lean"
CNF_PY_DIR = "/tmp/D5BATCH/cnf_py"
BATCH_DIR = "/workspace/research/STRC6/d5_batch"
MANIFEST_DIR = os.path.join(BATCH_DIR, "manifests")
LEAN_BIN = "/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"

CASES_D5_C6_BOUNDS: Dict[int, List[int]] = {
    5: list(range(7, 14)),
    6: list(range(7, 19)),
    7: list(range(7, 22)),
    8: list(range(8, 21)),
    9: list(range(9, 17)),
    10: [10, 12, 14, 16],
}


def profiles5(r0: int) -> List[Tuple[int, int, int]]:
    out: List[Tuple[int, int, int]] = []
    for k11 in range(r0 - 1):
        for k10 in range(r0 - 1 - k11):
            k01 = r0 - 2 - k11 - k10
            if k11 + k10 <= 4 and k11 + k01 <= 4 and k01 <= k10:
                out.append((k11, k10, k01))
    return out


def spec_key(spec: LeafSpec) -> str:
    return f"{spec.n}_{spec.r0}_{spec.kind}_{spec.k11}_{spec.k10}_{spec.k01}"


def load_cache() -> Dict[str, Dict[str, object]]:
    if os.path.exists(CACHE_PATH):
        with open(CACHE_PATH, "r") as f:
            return json.load(f)
    return {}


def save_cache(cache: Dict[str, Dict[str, object]]) -> None:
    os.makedirs(P1_DIR, exist_ok=True)
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w") as f:
        json.dump(cache, f, indent=2)
    os.replace(tmp, CACHE_PATH)


def get_lean_env() -> Dict[str, str]:
    res = subprocess.run(
        ["bash", "-c", "cd /workspace/conjectures/formal-conjectures && lake env printenv LEAN_PATH"],
        capture_output=True, text=True, check=True,
    )
    fc_lp = res.stdout.strip()
    lp = (
        f"{fc_lp}:/workspace/research/STRC6/l149:"
        "/workspace/research/STRC6:/workspace/research/STRC6/d5_lemmas:"
        "/workspace/research/STRC6/d5_batch"
    )
    return {"LEAN_PATH": lp}


def run_cegar_cached(spec: LeafSpec, cache: Dict[str, Dict[str, object]], phase: str) -> Dict[str, object]:
    key = spec_key(spec)
    if key in cache and cache[key].get("use_t2a") == spec.use_t2a:
        return cache[key]
    res = cegar_and_prune_leaf(spec, P1_DIR, phase, D=5, T=16, prune=True, certify=False)
    # Gate checks per D5_NEXT_PLAN.md §4.4
    assert res["status"] == "UNSAT"
    if res["extra_cuts_core"] > 1500 or res["cegar_s"] > 600.0:
        raise RuntimeError(
            f"§4.4 stop gate tripped on {spec.leaf_id}: "
            f"core={res['extra_cuts_core']}, cegar_s={res['cegar_s']}"
        )
    cache[key] = res
    save_cache(cache)
    return res


def build_and_freeze_specs(cache: Dict[str, Dict[str, object]]) -> List[LeafSpec]:
    print("=== P1.0: Probing r0=7, n=19..21 use_t2a policy & freezing 180-leaf plan ===", flush=True)
    r7_large_t2a: Dict[Tuple[int, int, int, int], bool] = {}
    for n in [21, 20, 19]:
        for (k11, k10, k01) in profiles5(7):
            sp_no = LeafSpec(n, 7, "light", k11, k10, k01, use_t2a=False)
            key = spec_key(sp_no)
            if key in cache:
                r7_large_t2a[(n, k11, k10, k01)] = bool(cache[key]["use_t2a"])
                continue
            r_no = cegar_and_prune_leaf(sp_no, P1_DIR, "P1_probe_not2a", D=5, T=16, prune=True, certify=False)
            if r_no["extra_cuts_core"] <= 50 and r_no["cegar_s"] <= 30.0:
                use_t2a = False
                chosen = r_no
            else:
                sp_yes = LeafSpec(n, 7, "light", k11, k10, k01, use_t2a=True)
                chosen = cegar_and_prune_leaf(sp_yes, P1_DIR, "P1_probe_t2a_fallback", D=5, T=16, prune=True, certify=False)
                use_t2a = True
            cache[key] = chosen
            save_cache(cache)
            r7_large_t2a[(n, k11, k10, k01)] = use_t2a
            print(
                f"  probe ({n},7) ({k11},{k10},{k01}): t2a={use_t2a}, "
                f"raw={chosen['extra_cuts_raw']}, core={chosen['extra_cuts_core']}, cegar_s={chosen['cegar_s']}",
                flush=True,
            )

    specs: List[LeafSpec] = []
    for n in CASES_D5_C6_BOUNDS[5]:
        specs.append(LeafSpec(n, 5, "unsplit", use_t2a=True))
    for n in CASES_D5_C6_BOUNDS[6]:
        specs.append(LeafSpec(n, 6, "unsplit", use_t2a=True))
    for n in CASES_D5_C6_BOUNDS[7]:
        for (k11, k10, k01) in profiles5(7):
            use_t2a = r7_large_t2a[(n, k11, k10, k01)] if n >= 19 else True
            specs.append(LeafSpec(n, 7, "light", k11, k10, k01, use_t2a=use_t2a))
    for n in CASES_D5_C6_BOUNDS[8]:
        for (k11, k10, k01) in profiles5(8):
            specs.append(LeafSpec(n, 8, "light", k11, k10, k01, use_t2a=True))
    for n in CASES_D5_C6_BOUNDS[9]:
        for (k11, k10, k01) in profiles5(9):
            if n == 16 and k11 >= 1:
                continue  # Eliminated tightly by lemma4_bounds_5_16_c6_tight
            specs.append(LeafSpec(n, 9, "light", k11, k10, k01, use_t2a=True))
    for n in CASES_D5_C6_BOUNDS[10]:
        specs.append(LeafSpec(n, 10, "r10Light", use_t2a=True))

    assert len(specs) == 180, f"Expected 180 leaves, got {len(specs)}"
    with open(FROZEN_PATH, "w") as f:
        json.dump(
            [
                {
                    "n": s.n, "r0": s.r0, "kind": s.kind,
                    "k11": s.k11, "k10": s.k10, "k01": s.k01,
                    "use_t2a": s.use_t2a, "leaf_id": s.leaf_id,
                }
                for s in specs
            ],
            f,
            indent=2,
        )
    return specs


def hardest_first_order(specs: List[LeafSpec]) -> List[LeafSpec]:
    by_key = {spec_key(s): s for s in specs}
    ordered_keys: List[str] = []
    # 1. r0=9: n=16 down to 9
    for n in range(16, 8, -1):
        for (k11, k10, k01) in profiles5(9):
            if n == 16 and k11 >= 1:
                continue
            ordered_keys.append(f"{n}_9_light_{k11}_{k10}_{k01}")
    # 2. r0=8: mid dense first, then larger n, then tiny n
    for n in [16, 15, 14, 17, 18, 19, 20, 13, 12, 11, 10, 9, 8]:
        for (k11, k10, k01) in profiles5(8):
            ordered_keys.append(f"{n}_8_light_{k11}_{k10}_{k01}")
    # 3. r0=7: dense 14..10, then 21..15, then 9..7
    for n in [14, 13, 12, 11, 10, 21, 20, 19, 18, 17, 16, 15, 9, 8, 7]:
        for (k11, k10, k01) in profiles5(7):
            ordered_keys.append(f"{n}_7_light_{k11}_{k10}_{k01}")
    # 4. r0=6: dense 12..15, then 16..18, then 11..7
    for n in [12, 13, 14, 15, 16, 17, 18, 11, 10, 9, 8, 7]:
        ordered_keys.append(f"{n}_6_unsplit_0_0_0")
    # 5. r0=10: 16, 14, 12, 10
    for n in [16, 14, 12, 10]:
        ordered_keys.append(f"{n}_10_r10Light_0_0_0")
    # 6. r0=5: 13..7
    for n in range(13, 6, -1):
        ordered_keys.append(f"{n}_5_unsplit_0_0_0")
    assert len(ordered_keys) == len(specs) == 180
    assert set(ordered_keys) == set(by_key.keys())
    return [by_key[k] for k in ordered_keys]


def run_cegar_all(specs: List[LeafSpec], cache: Dict[str, Dict[str, object]]) -> None:
    print("\n=== P1.1: Sequential hardest-first CEGAR + drat-trim prune (180 leaves) ===", flush=True)
    ordered = hardest_first_order(specs)
    for idx, sp in enumerate(ordered, 1):
        key = spec_key(sp)
        already = key in cache
        r = run_cegar_cached(sp, cache, "P1_cegar")
        if not already or idx % 15 == 0 or r["extra_cuts_core"] >= 50:
            print(
                f"  [{idx:3d}/180] {sp.leaf_id:28s}: core={r['extra_cuts_core']:3d} "
                f"(raw={r['extra_cuts_raw']:3d}) cegar={r['cegar_s']:6.2f}s prune={r['prune_s']:5.2f}s"
                f"{' [CACHED]' if already else ''}",
                flush=True,
            )


def _lean_mode_str(sp: LeafSpec) -> str:
    if sp.kind == "unsplit":
        return f"LeafMode.unsplit {'true' if sp.use_t2a else 'false'}"
    if sp.kind == "light":
        return f"LeafMode.light {sp.k11} {sp.k10} {sp.k01} {'true' if sp.use_t2a else 'false'}"
    if sp.kind == "r10Light":
        return "LeafMode.r10Light"
    raise ValueError(sp.kind)


def _lean_tuple_str(t: Sequence[int]) -> str:
    return f"({t[0]}, {t[1]}, {t[2]}, {t[3]}, {t[4]}, {t[5]})"


def write_cut_modules(specs: List[LeafSpec], cache: Dict[str, Dict[str, object]]) -> None:
    print("\n=== P1.2: Generating CutsD5_r{5..10}.lean ===", flush=True)
    by_r0: Dict[int, List[LeafSpec]] = {r: [] for r in [5, 6, 7, 8, 9, 10]}
    for sp in specs:
        by_r0[sp.r0].append(sp)

    for r0, r_specs in by_r0.items():
        mod_path = os.path.join(BATCH_DIR, f"CutsD5_r{r0}.lean")
        lines = [
            f"/-",
            f"  `CutsD5_r{r0}.lean`: Auto-generated `drat-trim` pruned `C6` residual cuts for `r0 = {r0}` ({len(r_specs)} leaves).",
            f"-/",
            f"",
            f"import CNFC6_D5",
            f"",
            f"namespace Erdos149",
            f"",
        ]
        leaf_entries: List[str] = []
        total_cuts = 0
        for sp in r_specs:
            r = cache[spec_key(sp)]
            cuts = r["extra_cuts"]
            total_cuts += len(cuts)
            cname = f"cuts_{sp.leaf_id}"
            if not cuts:
                lines.append(f"private def {cname} : List C6Tuple := []")
            else:
                lines.append(f"private def {cname} : List C6Tuple := [")
                for j in range(0, len(cuts), 4):
                    chunk = ", ".join(_lean_tuple_str(c) for c in cuts[j : j + 4])
                    comma = "," if j + 4 < len(cuts) else ""
                    lines.append(f"  {chunk}{comma}")
                lines.append("]")
            leaf_entries.append(
                f"  {{ n := {sp.n}, r0 := {sp.r0}, mode := {_lean_mode_str(sp)}, extraCuts := {cname} }}"
            )
        lines.append("")
        lines.append(f"def leavesD5_r{r0} : List LeafD5 := [")
        for idx_l, entry in enumerate(leaf_entries):
            comma = "," if idx_l + 1 < len(leaf_entries) else ""
            lines.append(f"{entry}{comma}")
        lines.append("]")
        lines.append("")
        lines.append(f"theorem leavesD5_r{r0}_length : leavesD5_r{r0}.length = {len(r_specs)} := rfl")
        lines.append("")
        lines.append("end Erdos149")
        lines.append("")
        with open(mod_path, "w") as f:
            f.write("\n".join(lines))
        print(f"  wrote CutsD5_r{r0}.lean ({len(r_specs)} leaves, {total_cuts} pruned cuts)", flush=True)


def compile_lean_modules(lean_env: Dict[str, str], mod_files: List[str]) -> None:
    for mf in mod_files:
        base = os.path.splitext(os.path.basename(mf))[0]
        olean_p = os.path.join(BATCH_DIR, f"{base}.olean")
        res = run_low_wait4(
            3000,
            [LEAN_BIN, "-j1", "-M", "3000", "-s", "65536", "-R", BATCH_DIR, "-o", olean_p, mf],
            P1_DIR,
            f"compile_{base}",
            env_extra=lean_env,
        )
        if res["rc"] != 0:
            raise RuntimeError(f"Lean compile failed for {mf}: rc={res['rc']}\n{res['stdout']}\n{res['stderr']}")
        print(f"  compiled {base}.olean cleanly (wall={res['wall_s']}s, rss={res['rss_mb']}MB)", flush=True)


def emit_and_verify_parity(specs: List[LeafSpec], cache: Dict[str, Dict[str, object]], lean_env: Dict[str, str]) -> None:
    print("\n=== P1.3: Lean EmitC6_D5 streaming emission + 100% SHA-256 byte-identity check ===", flush=True)
    os.makedirs(CNF_LEAN_DIR, exist_ok=True)
    os.makedirs(CNF_PY_DIR, exist_ok=True)
    os.makedirs(MANIFEST_DIR, exist_ok=True)

    emit_lean = os.path.join(BATCH_DIR, "EmitC6_D5.lean")
    # Run EmitC6_D5 group by group (r5..r10) or all; running per r0 keeps transient Heap super low!
    total_emit_wall = 0.0
    max_emit_rss = 0.0
    for r0 in [5, 6, 7, 8, 9, 10]:
        env = {**lean_env, "D5_EMIT_DIR": CNF_LEAN_DIR, "D5_EMIT_GROUP": f"r{r0}"}
        res = run_low_wait4(
            3000,
            [LEAN_BIN, "-j1", "-M", "3000", "-s", "65536", emit_lean],
            P1_DIR,
            f"emit_r{r0}",
            env_extra=env,
        )
        if res["rc"] != 0:
            raise RuntimeError(f"EmitC6_D5 failed for r{r0}: {res}")
        total_emit_wall += float(res["wall_s"])
        max_emit_rss = max(max_emit_rss, float(res["rss_mb"]))
        print(f"  Lean emitted r{r0}: wall={res['wall_s']}s, rss={res['rss_mb']}MB", flush=True)

    hashes: List[Dict[str, object]] = []
    sha_lines: List[str] = []
    for sp in specs:
        r = cache[spec_key(sp)]
        cuts = tuple(tuple(t) for t in r["extra_cuts"])
        full_sp = LeafSpec(sp.n, sp.r0, sp.kind, sp.k11, sp.k10, sp.k01, sp.use_t2a, cuts)
        cls, nv = cnf_d5_gen(full_sp, D=5, T=16)
        lean_p = os.path.join(CNF_LEAN_DIR, f"{full_sp.leaf_id}.cnf")
        py_p = os.path.join(CNF_PY_DIR, f"{full_sp.leaf_id}.cnf")
        if not os.path.exists(lean_p):
            raise FileNotFoundError(f"Missing Lean CNF: {lean_p}")
        audit_dimacs_file(lean_p, nv, len(cls))
        write_dimacs_stream(py_p, nv, cls)
        h_lean = sha256_file(lean_p)
        h_py = sha256_file(py_p)
        if h_lean != h_py:
            raise RuntimeError(f"SHA-256 mismatch on {full_sp.leaf_id}: lean={h_lean} vs py={h_py}")
        sz = os.path.getsize(lean_p)
        hashes.append({
            "leaf_id": full_sp.leaf_id, "n": full_sp.n, "r0": full_sp.r0, "kind": full_sp.kind,
            "k11": full_sp.k11, "k10": full_sp.k10, "k01": full_sp.k01, "use_t2a": full_sp.use_t2a,
            "nvars": nv, "nclauses": len(cls), "bytes": sz, "sha256": h_lean,
        })
        sha_lines.append(f"{h_lean}  {full_sp.leaf_id}.cnf")
        os.remove(py_p)

    with open(os.path.join(MANIFEST_DIR, "lean_cnf_sha256.txt"), "w") as f:
        f.write("\n".join(sha_lines) + "\n")
    with open(os.path.join(P1_DIR, "lean_cnf_hashes.json"), "w") as f:
        json.dump(hashes, f, indent=2)
    append_result({
        "phase": "P1_parity",
        "num_leaves": len(hashes),
        "byte_identical_count": len(hashes),
        "emit_total_wall_s": round(total_emit_wall, 3),
        "emit_max_rss_mb": max_emit_rss,
        "total_cnf_mb": round(sum(h["bytes"] for h in hashes) / (1 << 20), 2),
    })
    print(
        f"  100% BYTE-IDENTICAL & AUDITED: {len(hashes)}/180 leaves "
        f"(total CNF size {sum(h['bytes'] for h in hashes)/(1<<20):.2f} MB, "
        f"emit wall={total_emit_wall:.2f}s, max_rss={max_emit_rss}MB)",
        flush=True,
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", choices=["cegar", "cuts", "emit", "all"], default="all")
    args = ap.parse_args()
    os.makedirs(P1_DIR, exist_ok=True)
    cache = load_cache()
    if os.path.exists(FROZEN_PATH) and args.stage != "all":
        with open(FROZEN_PATH, "r") as f:
            raw = json.load(f)
        specs = [
            LeafSpec(x["n"], x["r0"], x["kind"], x["k11"], x["k10"], x["k01"], x["use_t2a"])
            for x in raw
        ]
    else:
        specs = build_and_freeze_specs(cache)

    if args.stage in ("cegar", "all"):
        run_cegar_all(specs, cache)
    if args.stage in ("cuts", "all"):
        write_cut_modules(specs, cache)
        lean_env = get_lean_env()
        cut_files = [os.path.join(BATCH_DIR, f"CutsD5_r{r}.lean") for r in [5, 6, 7, 8, 9, 10]]
        cut_files.append(os.path.join(BATCH_DIR, "LeavesD5.lean"))
        compile_lean_modules(lean_env, cut_files)
    if args.stage in ("emit", "all"):
        lean_env = get_lean_env()
        emit_and_verify_parity(specs, cache, lean_env)


if __name__ == "__main__":
    main()
