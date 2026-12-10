#!/usr/bin/env python3
"""
Phase 1D Lean #eval DIMACS CNF emission and 392/392 SHA-256 parity audit.
- Runs every EmitC6_D6_s<k>.lean sequentially via run_low_lean_candidate_v3.sh 400
  into /tmp/D6SAT/cnf_lean/
- Audits every EmitC6_D6_s<k>.lean source for exact emitShardD6 leavesD6_s<k> match
- Audits /tmp/D6SAT/cnf_lean filenames 1-to-1 against all 392 leafIdD6 strings
- Cross-checks 392/392 exact byte-identical SHA-256 vs d6_serializer.py + audit_dimacs_file.
"""

import hashlib
import json
import os
import re
import sys
import time
from typing import Dict, List

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from d6_harness import check_disk_guards
from d6_serializer import LeafSpecD6, audit_dimacs_file, cnf_d6_gen
from d6_specs import build_stage3b_specs
from lean_build import build_lean_env, run_lean_once

SRC_D6 = "/workspace/research/STRC6/d6sat/src/D6"
OLEAN_ROOT = "/tmp/D6SAT/olean"
CNF_DIR = "/tmp/D6SAT/cnf_lean"
CACHE_PATH = "/tmp/D6SAT/p1/leaf_cache.json"
MANIFEST_PATH = "/tmp/D6SAT/p1/shards_manifest.json"
OUT_JSON = "/tmp/D6SAT/p1/lean_cnf_manifest.json"
OUT_SHA = "/tmp/D6SAT/p1/lean_cnf_sha256.txt"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def py_dimacs_sha256(num_vars: int, cls: List[List[int]]) -> str:
    h = hashlib.sha256()
    h.update(f"p cnf {num_vars} {len(cls)}\n".encode("utf-8"))
    buf: List[str] = []
    for c in cls:
        buf.append(" ".join(str(x) for x in c) + " 0\n")
        if len(buf) >= 256:
            h.update("".join(buf).encode("utf-8"))
            buf.clear()
    if buf:
        h.update("".join(buf).encode("utf-8"))
    return h.hexdigest()


def audit_emit_sources(shards: List[dict]) -> None:
    leaves_data = open(os.path.join(SRC_D6, "LeavesD6_Data.lean"), "r", encoding="utf-8").read()
    expected_concat = " ++ ".join(m["symbol"] for m in shards)
    normalized_data = " ".join(leaves_data.split())
    assert expected_concat in normalized_data, (
        "LeavesD6_Data.leavesD6List does not match shard symbol concatenation!"
    )
    for m in shards:
        ep = os.path.join(SRC_D6, os.path.basename(m["emit_file"]))
        txt = open(ep, "r", encoding="utf-8").read()
        sname = m["shard"]
        sym = m["symbol"]
        assert f"import D6.EmitCore_D6" in txt, f"{ep} missing EmitCore_D6 import"
        assert f"import D6.CutsD6_{sname}" in txt, f"{ep} missing CutsD6_{sname} import"
        assert re.search(rf"^#eval\s+emitShardD6\s+{re.escape(sym)}\s*$", txt, re.MULTILINE), (
            f"{ep} does not call #eval emitShardD6 {sym}"
        )


def main() -> None:
    check_disk_guards()
    manifest = json.load(open(MANIFEST_PATH, "r", encoding="utf-8"))
    cache: Dict[str, dict] = json.load(open(CACHE_PATH, "r", encoding="utf-8"))
    shards = manifest["shards"]
    audit_emit_sources(shards)

    if os.path.isdir(CNF_DIR):
        for fn in os.listdir(CNF_DIR):
            if fn.endswith(".cnf"):
                os.remove(os.path.join(CNF_DIR, fn))
    os.makedirs(CNF_DIR, exist_ok=True)

    env = build_lean_env([OLEAN_ROOT])
    env["D6_EMIT_DIR"] = CNF_DIR

    t0 = time.monotonic()
    emit_stats = []
    max_hwm = 0
    for idx, m in enumerate(shards, 1):
        sname = m["shard"]
        ep = os.path.join(SRC_D6, os.path.basename(m["emit_file"]))
        res = run_lean_once(
            400,
            ["-j1", "-M", "1400", "-s", "65536", "-DElab.async=false", ep],
            ep,
            env,
            "Phase1D",
            f"D6.EmitC6_D6_{sname}",
            observe_smaps=True,
        )
        max_hwm = max(max_hwm, res["vmhwm_mb"] or 0)
        if res["rc"] != 0 or res["over_1gb"]:
            raise RuntimeError(f"Lean emitter failed on {ep}: {res}")
        emit_stats.append({
            "shard": sname,
            "wall_s": res["wall_s"],
            "vmhwm_mb": res["vmhwm_mb"],
            "anon_mb": res["anon_mb"],
            "stdout": res["stdout"].strip(),
        })
        if idx <= 5 or idx == len(shards) or idx % 10 == 0:
            print(
                f"[Phase1D {idx}/{len(shards)}] EmitC6_D6_{sname}: rc=0 wall={res['wall_s']}s VmHWM={res['vmhwm_mb']}MB",
                flush=True,
            )

    specs = build_stage3b_specs()
    expected_files = {f"{s.leaf_id}.cnf" for s in specs}
    actual_files = {fn for fn in os.listdir(CNF_DIR) if not fn.startswith(".")}
    assert actual_files == expected_files, (
        f"File mismatch in {CNF_DIR}: missing={expected_files - actual_files}, extra={actual_files - expected_files}"
    )

    records = []
    sha_lines = []
    for i, s in enumerate(specs, 1):
        lid = s.leaf_id
        ent = cache[lid]
        full_spec = LeafSpecD6(
            n=s.n, r0=s.r0, kind=s.kind,
            k11=s.k11, k10=s.k10, k01=s.k01,
            use_t2m=s.use_t2m,
            extra_cuts=tuple(tuple(int(x) for x in t) for t in ent["extra_cuts"]),  # type: ignore[misc]
        )
        cls, nv = cnf_d6_gen(full_spec, D=6, T=21)
        cnf_path = os.path.join(CNF_DIR, f"{lid}.cnf")
        audit_dimacs_file(cnf_path, nv, len(cls))
        lean_sha = sha256_file(cnf_path)
        py_sha = py_dimacs_sha256(nv, cls)
        assert lean_sha == py_sha, f"SHA-256 parity mismatch on {lid}: lean={lean_sha} vs py={py_sha}"
        records.append({
            "leaf_id": lid,
            "nvars": nv,
            "nclauses": len(cls),
            "bytes": os.path.getsize(cnf_path),
            "sha256": lean_sha,
        })
        sha_lines.append(f"{lean_sha}  {lid}.cnf\n")

    with open(OUT_SHA, "w", encoding="utf-8") as sf:
        sf.writelines(sha_lines)
    summary = {
        "total_cnfs": len(records),
        "parity_ok": len(records),
        "audit_ok": len(records),
        "max_emit_vmhwm_mb": max_hwm,
        "wall_s": round(time.monotonic() - t0, 2),
        "total_cnf_bytes": sum(r["bytes"] for r in records),
        "emit_shards": emit_stats,
        "leaves": records,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as jf:
        json.dump(summary, jf, indent=2)
    print(
        f"[Phase1D] COMPLETE in {summary['wall_s']}s: {len(records)}/392 Lean CNFs emitted, audited, and 100% SHA-256 byte-identical! "
        f"(max VmHWM={max_hwm}MB, total={summary['total_cnf_bytes'] / (1 << 20):.2f} MiB)",
        flush=True,
    )


if __name__ == "__main__":
    main()
