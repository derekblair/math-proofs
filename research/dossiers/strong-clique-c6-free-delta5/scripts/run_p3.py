#!/usr/bin/env python3
"""
Phase 3 Runner for D5 batch (Option A: 100% of 59 cells via independent reenc lineage):
- Runs d5_batch/reenc/reenc_leaf.py + CaDiCaL LRAT + cake_lpr_safe via run_low_d5.sh 2500
  across all 180 frozen leaf specs (covering 100% of the 59 cells in casesD5C6).
- Runs 3 mirror (k10 < k01) spot-checks across r0 in {7, 8, 9} and independent SAT non-vacuity controls.
- Deletes per-leaf .cnf / .lrat after cake_lpr_safe verification.
- Stops IMMEDIATELY on any discrepancy (SAT at T=16, audit fail, or cake_lpr failure).
"""

import json
import os
import sys
import time
from typing import Dict, List

sys.path.insert(0, "/workspace/research/STRC6/d5_batch")

from d5_serializer import LeafSpec
from d5_harness import (
    append_result,
    certify_cnf_file,
    handle_sat_stop,
    run_low_wait4,
    sha256_file,
)

FROZEN_PATH = "/tmp/D5BATCH/p1/frozen_specs.json"
REENC_DIR = "/tmp/D5BATCH/reenc"
CACHE_PATH = os.path.join(REENC_DIR, "reenc_cache.json")
REENC_LEAF_PY = "/workspace/research/STRC6/d5_batch/reenc/reenc_leaf.py"
MANIFEST_DIR = "/workspace/research/STRC6/d5_batch/manifests"


def load_cache() -> Dict[str, Dict[str, object]]:
    if os.path.exists(CACHE_PATH):
        with open(CACHE_PATH, "r") as f:
            return json.load(f)
    return {}


def save_cache(cache: Dict[str, Dict[str, object]]) -> None:
    os.makedirs(REENC_DIR, exist_ok=True)
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w") as f:
        json.dump(cache, f, indent=2)
    os.replace(tmp, CACHE_PATH)


def run_reenc_one(
    tag: str, n: int, r0: int, kind: str, k11: int, k10: int, k01: int, use_t2a: bool, T: int
) -> Dict[str, object]:
    cnf_p = os.path.join(REENC_DIR, f"{tag}.cnf")
    lrat_p = os.path.join(REENC_DIR, f"{tag}.lrat")
    json_p = os.path.join(REENC_DIR, f"{tag}.json")
    cmd = [
        "python3", REENC_LEAF_PY,
        "--n", str(n), "--r0", str(r0), "--kind", kind,
        "--k11", str(k11), "--k10", str(k10), "--k01", str(k01),
        "--D", "5", "--T", str(T),
        "--cnf-out", cnf_p, "--json-out", json_p,
    ]
    if not use_t2a:
        cmd.append("--no-t2a")

    try:
        rr = run_low_wait4(2500, cmd, REENC_DIR, f"re_{tag}")
        if rr["rc"] != 0:
            raise RuntimeError(f"reenc_leaf failed on {tag}: {rr}")
        with open(json_p, "r") as f:
            data = json.load(f)

        if data["status"] == "SAT":
            if T == 16:
                sp = LeafSpec(n, r0, kind, k11, k10, k01, use_t2a=use_t2a)
                handle_sat_stop(sp, data, f"P3_reenc_{tag}")
            if not data.get("witness_verified"):
                raise RuntimeError(f"reenc SAT control failed verify_witness on {tag}: {data}")
            return {
                "tag": tag, "n": n, "r0": r0, "kind": kind,
                "k11": k11, "k10": k10, "k01": k01, "use_t2a": use_t2a, "T": T,
                "status": "SAT_VERIFIED",
                "witness_stats": data["witness_stats"],
                "rounds": data["rounds"],
                "cegar_s": data["cegar_s"],
            }

        if data["status"] != "UNSAT":
            raise RuntimeError(f"Unexpected status on {tag}: {data}")
        cert = certify_cnf_file(cnf_p, lrat_p, REENC_DIR, f"re_{tag}")
        return {
            "tag": tag, "n": n, "r0": r0, "kind": kind,
            "k11": k11, "k10": k10, "k01": k01, "use_t2a": use_t2a, "T": T,
            "status": "VERIFIED_UNSAT",
            "base_vars": data["base_vars"],
            "base_clauses": data["base_clauses"],
            "seed_c6_cuts": data["seed_c6_cuts"],
            "cegar_added_c6_cuts": data["cegar_added_c6_cuts"],
            "rounds": data["rounds"],
            "cegar_s": data["cegar_s"],
            "lrat_bytes": cert["lrat_bytes"],
            "lrat_mb": cert["lrat_mb"],
            "lrat_sha256": cert["lrat_sha256"],
            "cnf_sha256": cert["cnf_sha256"],
            "lrat_wall_s": cert["lrat_wall_s"],
            "cake_wall_s": cert["cake_wall_s"],
            "cake_rss_mb": cert["cake_rss_mb"],
            "cake_stdout": cert["cake_stdout"],
        }
    finally:
        for p in (cnf_p, lrat_p, json_p):
            if os.path.exists(p):
                os.remove(p)


def main() -> None:
    os.makedirs(REENC_DIR, exist_ok=True)
    os.makedirs(MANIFEST_DIR, exist_ok=True)
    with open(FROZEN_PATH, "r") as f:
        specs: List[Dict[str, object]] = json.load(f)

    cache = load_cache()
    t0 = time.monotonic()

    print(f"=== P3: Independent d5_reenc across {len(specs)} leaves (59/59 cells) ===", flush=True)
    results: List[Dict[str, object]] = []
    cells_covered = set()

    for idx, entry in enumerate(specs, 1):
        leaf_id = str(entry["leaf_id"])
        cells_covered.add((int(entry["n"]), int(entry["r0"])))
        cached = cache.get(leaf_id)
        if cached and cached.get("status") == "VERIFIED_UNSAT":
            rec = cached
            if idx % 20 == 0 or float(rec["lrat_mb"]) >= 0.5:
                print(f"  [{idx:3d}/{len(specs)}] {leaf_id:28s}: CACHED reenc VERIFIED UNSAT", flush=True)
        else:
            rec = run_reenc_one(
                leaf_id,
                int(entry["n"]), int(entry["r0"]), str(entry["kind"]),
                int(entry["k11"]), int(entry["k10"]), int(entry["k01"]),
                bool(entry["use_t2a"]), T=16,
            )
            assert rec["status"] == "VERIFIED_UNSAT"
            rec["phase"] = "P3_reenc"
            cache[leaf_id] = rec
            save_cache(cache)
            append_result(rec)
            print(
                f"  [{idx:3d}/{len(specs)}] {leaf_id:28s}: VERIFIED UNSAT "
                f"added_cuts={rec['cegar_added_c6_cuts']:3d} lrat={rec['lrat_mb']:6.3f}MB "
                f"cake_rss={rec['cake_rss_mb']:6.2f}MB",
                flush=True,
            )
        results.append(rec)

    assert len(cells_covered) == 59, f"Expected 59 cells covered, got {len(cells_covered)}"

    # k10 < k01 mirror symmetry spot-checks
    mirrors = [
        ("mirror_12_7_023", 12, 7, "light", 0, 2, 3, True, 16, "VERIFIED_UNSAT"),
        ("mirror_14_8_024", 14, 8, "light", 0, 2, 4, True, 16, "VERIFIED_UNSAT"),
        ("mirror_14_9_034", 14, 9, "light", 0, 3, 4, True, 16, "VERIFIED_UNSAT"),
    ]
    mirror_res = []
    print("\n=== P3 Mirror Spot-Checks (k10 < k01) & Independent SAT Controls ===", flush=True)
    for tag, n, r0, kind, k11, k10, k01, use_t2a, T, exp in mirrors:
        rec = cache.get(tag) or run_reenc_one(tag, n, r0, kind, k11, k10, k01, use_t2a, T)
        assert rec["status"] == exp
        rec["phase"] = "P3_mirror"
        cache[tag] = rec
        save_cache(cache)
        append_result(rec)
        mirror_res.append(rec)
        print(f"  {tag}: {rec['status']} (cake_rss={rec['cake_rss_mb']}MB)", flush=True)

    # Independent SAT non-vacuity controls via reenc (covering unsplit & light)
    sat_controls = [
        ("re_ctrl_10_6_T15", 10, 6, "unsplit", 0, 0, 0, True, 15, "SAT_VERIFIED"),
        ("re_ctrl_12_6_T14", 12, 6, "unsplit", 0, 0, 0, True, 14, "SAT_VERIFIED"),
        ("re_ctrl_10_7_032_T12", 10, 7, "light", 0, 3, 2, True, 12, "SAT_VERIFIED"),
        ("re_ctrl_10_7_131_T10", 10, 7, "light", 1, 3, 1, True, 10, "SAT_VERIFIED"),
    ]
    ctrl_res = []
    for tag, n, r0, kind, k11, k10, k01, use_t2a, T, exp in sat_controls:
        rec = cache.get(tag) or run_reenc_one(tag, n, r0, kind, k11, k10, k01, use_t2a, T)
        assert rec["status"] == exp
        rec["phase"] = "P3_sat_ctrl"
        cache[tag] = rec
        save_cache(cache)
        append_result(rec)
        ctrl_res.append(rec)
        print(f"  {tag}: {rec['status']} (stats={rec['witness_stats']})", flush=True)

    manifest_p = os.path.join(MANIFEST_DIR, "reenc_manifest.json")
    manifest_payload = {
        "batch": "D5_T16_C6Free_OptionA",
        "cells_covered": len(cells_covered),
        "num_leaves": len(results),
        "all_verified_unsat": all(r["status"] == "VERIFIED_UNSAT" for r in results),
        "mirrors": mirror_res,
        "sat_controls": ctrl_res,
        "max_cake_rss_mb": max(float(r["cake_rss_mb"]) for r in results),
        "wall_s": round(time.monotonic() - t0, 2),
        "leaves": results,
    }
    with open(manifest_p, "w") as f:
        json.dump(manifest_payload, f, indent=2)
    with open(manifest_p + ".sha256", "w") as f:
        f.write(f"{sha256_file(manifest_p)}  {manifest_p}\n")
    append_result({"phase": "P3_summary", **{k: v for k, v in manifest_payload.items() if k not in ("leaves", "mirrors", "sat_controls")}})
    print(f"\nPHASE 3 COMPLETE: {len(cells_covered)}/59 cells & {len(results)} leaves VERIFIED UNSAT via independent reenc!", flush=True)


if __name__ == "__main__":
    main()
