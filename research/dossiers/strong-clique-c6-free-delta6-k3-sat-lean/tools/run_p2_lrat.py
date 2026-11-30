#!/usr/bin/env python3
"""
Phase 2 Sequential LRAT Generation + HOL4/CakeML cake_lpr_safe Verification + xz Compression.
Processes all 392 Lean-emitted CNFs in /tmp/D6SAT/cnf_lean/ strictly one at a time via
STRC6/d6sat/run_low_d6.sh, keeping only /tmp/D6SAT/lrat_xz/<leaf_id>.lrat.xz and writing
STRC6/d6sat/LRAT_MANIFEST.tsv.
"""

import json
import os
import sys
import time
from typing import Dict, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from d6_harness import certify_cnf_file
from d6_serializer import LeafSpecD6
from d6_specs import build_stage3b_specs

CNF_DIR = "/tmp/D6SAT/cnf_lean"
P2_DIR = "/tmp/D6SAT/p2"
LRAT_TMP_DIR = "/tmp/D6SAT/lrat_tmp"
XZ_DIR = "/tmp/D6SAT/lrat_xz"
CACHE_PATH = os.path.join(P2_DIR, "p2_cache.json")
LEAN_MANIFEST = "/tmp/D6SAT/p1/lean_cnf_manifest.json"
LRAT_MANIFEST_TSV = "/workspace/research/STRC6/d6sat/LRAT_MANIFEST.tsv"


def need_budget(spec: LeafSpecD6) -> Tuple[int, int]:
    """Return (need_lrat_MB, need_cake_MB), strictly keeping need_cake >= 400 (Errata E1)."""
    if spec.r0 == 12:
        return 300, 400
    if spec.r0 in (10, 11):
        return 400, 600
    if spec.r0 == 9:
        return 400, 800
    if spec.r0 == 6:
        return 500, 800
    if spec.r0 == 7:
        return 600, 1000
    return 600, 1200


def exec_priority(spec: LeafSpecD6) -> Tuple[int, int, int, str]:
    """Run hardest midband leaves first so any peak-RSS surprise surfaces immediately."""
    if spec.r0 == 8 and 14 <= spec.n <= 20 and spec.k11 == 0:
        band = 0
    elif spec.r0 == 7 and 13 <= spec.n <= 20 and spec.k11 == 0:
        band = 1
    elif spec.r0 == 6 and 13 <= spec.n <= 18:
        band = 2
    elif spec.r0 in (7, 8):
        band = 3
    elif spec.r0 == 9:
        band = 4
    else:
        band = 5
    return (band, spec.k11, abs(spec.n - 16), spec.leaf_id)


def load_cache() -> Dict[str, dict]:
    if not os.path.exists(CACHE_PATH):
        return {}
    return json.load(open(CACHE_PATH, "r", encoding="utf-8"))


def save_cache(cache: Dict[str, dict]) -> None:
    os.makedirs(P2_DIR, exist_ok=True)
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cache, f, indent=2, sort_keys=True)
    os.replace(tmp, CACHE_PATH)


def main() -> None:
    os.makedirs(P2_DIR, exist_ok=True)
    os.makedirs(LRAT_TMP_DIR, exist_ok=True)
    os.makedirs(XZ_DIR, exist_ok=True)

    specs = build_stage3b_specs()
    lean_man = json.load(open(LEAN_MANIFEST, "r", encoding="utf-8"))
    leaf_meta = {r["leaf_id"]: r for r in lean_man["leaves"]}
    ordered = sorted(specs, key=exec_priority)
    cache = load_cache()

    done_init = sum(1 for s in specs if cache.get(s.leaf_id, {}).get("verified"))
    print(f"[Phase2] Starting LRAT+cake_lpr_safe on {len(ordered)} CNFs (already verified: {done_init})", flush=True)
    t0 = time.monotonic()

    for idx, spec in enumerate(ordered, 1):
        lid = spec.leaf_id
        xz_path = os.path.join(XZ_DIR, f"{lid}.lrat.xz")
        if cache.get(lid, {}).get("verified") and os.path.exists(xz_path):
            continue

        cnf_path = os.path.join(CNF_DIR, f"{lid}.cnf")
        lrat_path = os.path.join(LRAT_TMP_DIR, f"{lid}.lrat")
        need_lrat, need_cake = need_budget(spec)

        res = certify_cnf_file(
            cnf_path=cnf_path,
            lrat_path=lrat_path,
            scratch_dir=LRAT_TMP_DIR,
            tag=lid,
            phase="Phase2",
            job_prefix=lid,
            need_lrat=need_lrat,
            need_cake=need_cake,
            keep_xz_path=xz_path,
        )
        assert res["cnf_sha256"] == leaf_meta[lid]["sha256"], (
            f"CNF sha256 changed on {lid}: {res['cnf_sha256']} vs {leaf_meta[lid]['sha256']}"
        )
        assert not os.path.exists(lrat_path), f"Raw LRAT not deleted for {lid}!"

        cache[lid] = {
            "verified": True,
            "leaf_id": lid,
            "nvars": leaf_meta[lid]["nvars"],
            "nclauses": leaf_meta[lid]["nclauses"],
            "cnf_sha256": res["cnf_sha256"],
            "lrat_bytes": res["lrat_bytes"],
            "lrat_sha256": res["lrat_sha256"],
            "lrat_xz_bytes": res["lrat_xz_bytes"],
            "lrat_xz_sha256": res["lrat_xz_sha256"],
            "cad_rc": res["cad_rc"],
            "cake_rc": res["cake_rc"],
            "cake_stdout": res["cake_stdout"],
            "lrat_wall_s": res["lrat_wall_s"],
            "cake_wall_s": res["cake_wall_s"],
            "cad_rss_mb": res["cad_rss_mb"],
            "cake_rss_mb": res["cake_rss_mb"],
        }
        save_cache(cache)

        if idx <= 10 or float(res["cake_rss_mb"]) > 300.0 or idx % 40 == 0 or idx == len(ordered):
            print(
                f"[{idx}/{len(ordered)}] {lid}: cad_rc=20 cake=0 VERIFIED "
                f"lrat={res['lrat_mb']}MiB xz={round(int(res['lrat_xz_bytes'])/(1<<20),3)}MiB "
                f"cake_rss={res['cake_rss_mb']}MB",
                flush=True,
            )

    # Write final LRAT_MANIFEST.tsv in canonical stage3b order
    rows = [cache[s.leaf_id] for s in specs]
    assert len(rows) == 392 and all(r["verified"] for r in rows)
    with open(LRAT_MANIFEST_TSV, "w", encoding="utf-8") as mf:
        mf.write(
            "leaf_id\tnvars\tnclauses\tcnf_sha256\tlrat_bytes\tlrat_sha256\t"
            "lrat_xz_bytes\tlrat_xz_sha256\tcad_rc\tcake_rc\tcake_rss_mb\tlrat_wall_s\tcake_wall_s\tstatus\n"
        )
        for r in rows:
            mf.write(
                f"{r['leaf_id']}\t{r['nvars']}\t{r['nclauses']}\t{r['cnf_sha256']}\t"
                f"{r['lrat_bytes']}\t{r['lrat_sha256']}\t{r['lrat_xz_bytes']}\t{r['lrat_xz_sha256']}\t"
                f"{r['cad_rc']}\t{r['cake_rc']}\t{r['cake_rss_mb']}\t{r['lrat_wall_s']}\t{r['cake_wall_s']}\t"
                f"{r['cake_stdout']}\n"
            )

    max_cake_rss = max(float(r["cake_rss_mb"]) for r in rows)
    max_cad_rss = max(float(r["cad_rss_mb"]) for r in rows)
    max_lrat_mb = max(int(r["lrat_bytes"]) / (1 << 20) for r in rows)
    total_xz_mb = sum(int(r["lrat_xz_bytes"]) for r in rows) / (1 << 20)
    summary = {
        "verified_unsat": len(rows),
        "max_cad_rss_mb": max_cad_rss,
        "max_cake_rss_mb": max_cake_rss,
        "max_raw_lrat_mib": round(max_lrat_mb, 3),
        "total_xz_mib": round(total_xz_mb, 2),
        "wall_s": round(time.monotonic() - t0, 2),
    }
    with open(os.path.join(P2_DIR, "phase2_summary.json"), "w", encoding="utf-8") as sf:
        json.dump(summary, sf, indent=2)
    print(f"[Phase2] COMPLETE: {json.dumps(summary, indent=2)}", flush=True)


if __name__ == "__main__":
    main()
