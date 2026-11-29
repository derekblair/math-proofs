#!/usr/bin/env python3
"""
Phase 2 Runner for D5 batch (Δ = 5, T = 16):
Sequential cadical -q --lrat=true --binary=true (NO -t) + cake_lpr_safe (s VERIFIED UNSAT)
via run_low_d5.sh 2500 on every Lean-emitted authoritative CNF in /tmp/D5BATCH/cnf_lean/.
Compresses verified LRAT proofs via xz -1 into /tmp/D5BATCH/lrat_xz/ (deleting raw .lrat),
resumes cleanly from /tmp/D5BATCH/p2/cert_cache.json, and writes manifests:
- STRC6/d5_batch/manifests/lean_cert_manifest.json
- STRC6/d5_batch/manifests/lean_lrat_xz_sha256.txt
"""

import json
import os
import sys
import time
from typing import Dict, List

sys.path.insert(0, "/workspace/research/STRC6/d5_batch")

from d5_harness import (
    append_result,
    certify_cnf_file,
    sha256_file,
)

P1_HASHES = "/tmp/D5BATCH/p1/lean_cnf_hashes.json"
P2_DIR = "/tmp/D5BATCH/p2"
CACHE_PATH = os.path.join(P2_DIR, "cert_cache.json")
CNF_LEAN_DIR = "/tmp/D5BATCH/cnf_lean"
LRAT_DIR = "/tmp/D5BATCH/lrat"
LRAT_XZ_DIR = "/tmp/D5BATCH/lrat_xz"
MANIFEST_DIR = "/workspace/research/STRC6/d5_batch/manifests"


def load_cache() -> Dict[str, Dict[str, object]]:
    if os.path.exists(CACHE_PATH):
        with open(CACHE_PATH, "r") as f:
            return json.load(f)
    return {}


def save_cache(cache: Dict[str, Dict[str, object]]) -> None:
    os.makedirs(P2_DIR, exist_ok=True)
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w") as f:
        json.dump(cache, f, indent=2)
    os.replace(tmp, CACHE_PATH)


def main() -> None:
    os.makedirs(P2_DIR, exist_ok=True)
    os.makedirs(LRAT_DIR, exist_ok=True)
    os.makedirs(LRAT_XZ_DIR, exist_ok=True)
    os.makedirs(MANIFEST_DIR, exist_ok=True)

    with open(P1_HASHES, "r") as f:
        leaves: List[Dict[str, object]] = json.load(f)

    cache = load_cache()
    results: List[Dict[str, object]] = []
    xz_sha_lines: List[str] = []

    print(f"=== P2: Sequential CaDiCaL LRAT + cake_lpr_safe on {len(leaves)} Lean CNFs ===", flush=True)
    t_start = time.monotonic()

    for idx, entry in enumerate(leaves, 1):
        leaf_id = str(entry["leaf_id"])
        cnf_sha = str(entry["sha256"])
        cnf_p = os.path.join(CNF_LEAN_DIR, f"{leaf_id}.cnf")
        lrat_p = os.path.join(LRAT_DIR, f"{leaf_id}.lrat")
        xz_p = os.path.join(LRAT_XZ_DIR, f"{leaf_id}.lrat.xz")

        if not os.path.exists(cnf_p):
            raise FileNotFoundError(f"Missing authoritative Lean CNF: {cnf_p}")
        actual_sha = sha256_file(cnf_p)
        if actual_sha != cnf_sha:
            raise RuntimeError(f"Lean CNF SHA-256 drifted on {leaf_id}: {actual_sha} != {cnf_sha}")

        cached = cache.get(leaf_id)
        if (
            cached
            and cached.get("cnf_sha256") == cnf_sha
            and os.path.exists(xz_p)
            and sha256_file(xz_p) == cached.get("lrat_xz_sha256")
            and str(cached.get("cake_stdout", "")).endswith("s VERIFIED UNSAT")
        ):
            rec = cached
            if idx % 20 == 0 or float(rec["lrat_mb"]) >= 0.5:
                print(
                    f"  [{idx:3d}/{len(leaves)}] {leaf_id:28s}: CACHED "
                    f"lrat={rec['lrat_mb']}MB cake_rss={rec['cake_rss_mb']}MB",
                    flush=True,
                )
        else:
            cert = certify_cnf_file(cnf_p, lrat_p, P2_DIR, f"p2_{leaf_id}", keep_xz_path=xz_p)
            rec = {
                "phase": "P2_cert",
                "leaf_id": leaf_id,
                "n": entry["n"],
                "r0": entry["r0"],
                "kind": entry["kind"],
                "k11": entry["k11"],
                "k10": entry["k10"],
                "k01": entry["k01"],
                "use_t2a": entry["use_t2a"],
                "nvars": entry["nvars"],
                "nclauses": entry["nclauses"],
                "verified_unsat": True,
                **cert,
            }
            cache[leaf_id] = rec
            save_cache(cache)
            append_result(rec)
            print(
                f"  [{idx:3d}/{len(leaves)}] {leaf_id:28s}: VERIFIED UNSAT "
                f"lrat={rec['lrat_mb']:6.3f}MB xz={round(rec['lrat_xz_bytes']/(1<<20),3):5.3f}MB "
                f"lrat_s={rec['lrat_wall_s']:5.2f}s cake_s={rec['cake_wall_s']:5.2f}s "
                f"cake_rss={rec['cake_rss_mb']:6.2f}MB",
                flush=True,
            )

        results.append(rec)
        xz_sha_lines.append(f"{rec['lrat_xz_sha256']}  {leaf_id}.lrat.xz")

    manifest_p = os.path.join(MANIFEST_DIR, "lean_cert_manifest.json")
    manifest_payload = {
        "batch": "D5_T16_C6Free",
        "num_leaves": len(results),
        "all_verified_unsat": all(
            r.get("verified_unsat") and str(r.get("cake_stdout", "")).endswith("s VERIFIED UNSAT")
            for r in results
        ),
        "total_lrat_mb": round(sum(float(r["lrat_bytes"]) for r in results) / (1 << 20), 3),
        "total_lrat_xz_mb": round(sum(float(r["lrat_xz_bytes"]) for r in results) / (1 << 20), 3),
        "max_cake_rss_mb": max(float(r["cake_rss_mb"]) for r in results),
        "max_lrat_wall_s": max(float(r["lrat_wall_s"]) for r in results),
        "max_cake_wall_s": max(float(r["cake_wall_s"]) for r in results),
        "wall_s": round(time.monotonic() - t_start, 2),
        "leaves": results,
    }
    with open(manifest_p, "w") as f:
        json.dump(manifest_payload, f, indent=2)
    with open(os.path.join(MANIFEST_DIR, "lean_lrat_xz_sha256.txt"), "w") as f:
        f.write("\n".join(xz_sha_lines) + "\n")
    with open(manifest_p + ".sha256", "w") as f:
        f.write(f"{sha256_file(manifest_p)}  {manifest_p}\n")
    append_result({"phase": "P2_summary", **{k: v for k, v in manifest_payload.items() if k != "leaves"}})
    print(
        f"\nPHASE 2 COMPLETE: {len(results)}/{len(leaves)} leaves s VERIFIED UNSAT "
        f"(total LRAT {manifest_payload['total_lrat_mb']} MB -> xz {manifest_payload['total_lrat_xz_mb']} MB, "
        f"max cake RSS {manifest_payload['max_cake_rss_mb']} MB)",
        flush=True,
    )


if __name__ == "__main__":
    main()
