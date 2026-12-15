#!/usr/bin/env python3
"""
Phase 1B CEGAR + drat-trim pruning driver across all 392 Stage 3b+ leaves.
Runs cegar_leaf.py + cadical + drat-trim strictly sequentially via run_low_d6.sh,
ordered hardest-first, with atomic checkpointing at /tmp/D6SAT/p1/leaf_cache.json
and immediate SAT_STOP guard.
"""

import json
import os
import sys
import time
from typing import Dict, List, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")
from d6_harness import handle_sat_stop, prune_extra_cuts, run_low_wait4
from d6_serializer import C6Tuple, LeafSpecD6
from d6_specs import build_stage3b_specs

P1_DIR = "/tmp/D6SAT/p1"
SCRATCH_DIR = os.path.join(P1_DIR, "scratch")
CACHE_PATH = os.path.join(P1_DIR, "leaf_cache.json")
CEGAR_PY = "/workspace/research/STRC6/d6sat/tools/cegar_leaf.py"


def hardness_priority(spec: LeafSpecD6) -> Tuple[int, int, int, str]:
    """Order mid-band hardest leaves first so any problem surfaces immediately."""
    if spec.r0 == 8 and 13 <= spec.n <= 20 and spec.k11 == 0:
        band = 0
    elif spec.r0 == 7 and 12 <= spec.n <= 21 and spec.k11 == 0:
        band = 1
    elif spec.r0 == 6 and 12 <= spec.n <= 20:
        band = 2
    elif spec.r0 == 9 and spec.k11 == 0:
        band = 3
    elif spec.r0 in (7, 8) and 12 <= spec.n <= 24:
        band = 4
    elif spec.r0 in (6, 7):
        band = 5
    else:
        band = 6
    return (band, spec.k11, abs(spec.n - 16), spec.leaf_id)


def load_cache() -> Dict[str, dict]:
    if not os.path.exists(CACHE_PATH):
        return {}
    with open(CACHE_PATH, "r", encoding="utf-8") as f:
        return json.load(f)


def save_cache(cache: Dict[str, dict]) -> None:
    os.makedirs(P1_DIR, exist_ok=True)
    tmp = CACHE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cache, f, indent=2, sort_keys=True)
    os.replace(tmp, CACHE_PATH)


def main() -> None:
    os.makedirs(P1_DIR, exist_ok=True)
    os.makedirs(SCRATCH_DIR, exist_ok=True)
    specs = build_stage3b_specs()
    ordered = sorted(specs, key=hardness_priority)
    cache = load_cache()

    done_init = sum(1 for s in specs if cache.get(s.leaf_id, {}).get("done"))
    print(f"[Phase1B] Starting on {len(ordered)} leaves (already done: {done_init})", flush=True)
    t_start = time.monotonic()

    for idx, spec in enumerate(ordered, 1):
        lid = spec.leaf_id
        if cache.get(lid, {}).get("done"):
            continue

        out_json = os.path.join(SCRATCH_DIR, f"{lid}_cegar.json")
        cmd = [
            "python3", "-B", CEGAR_PY,
            "--n", str(spec.n),
            "--r0", str(spec.r0),
            "--kind", spec.kind,
            "--k11", str(spec.k11),
            "--k10", str(spec.k10),
            "--k01", str(spec.k01),
            "--max-per-round", "50",
            "--out-json", out_json,
        ]
        if spec.use_t2m:
            cmd.append("--use-t2m")

        need_cegar = 250 if spec.n <= 22 else 400
        run_res = run_low_wait4(
            need_cegar, cmd, SCRATCH_DIR, f"ceg_{lid}", "Phase1B", f"{lid}:cegar"
        )
        if run_res["rc"] != 0:
            raise RuntimeError(
                f"cegar_leaf.py failed on {lid}: rc={run_res['rc']} err={run_res['stderr']}"
            )
        with open(out_json, "r", encoding="utf-8") as f:
            ceg = json.load(f)
        if os.path.exists(out_json):
            os.remove(out_json)

        if ceg["status"] == "SAT":
            stop_md = "/workspace/research/STRC6/d6sat/SAT_STOP.md"
            with open(stop_md, "w", encoding="utf-8") as sf:
                sf.write(f"# SAT_STOP triggered during Phase 1B\nLeaf: `{lid}`\n")
            handle_sat_stop(spec, ceg, "Phase1B_CEGAR")

        assert ceg["status"] == "UNSAT", f"Unexpected status on {lid}: {ceg['status']}"
        raw_cuts: List[C6Tuple] = [tuple(int(x) for x in t) for t in ceg["extra_cuts"]]  # type: ignore[misc]

        if raw_cuts:
            pruned_cuts, prune_s = prune_extra_cuts(
                spec, raw_cuts, SCRATCH_DIR, "Phase1B", lid, need_drat=400, D=6, T=21
            )
        else:
            pruned_cuts, prune_s = [], 0.0

        cache[lid] = {
            "done": True,
            "leaf_id": lid,
            "n": spec.n,
            "r0": spec.r0,
            "kind": spec.kind,
            "k11": spec.k11,
            "k10": spec.k10,
            "k01": spec.k01,
            "use_t2m": spec.use_t2m,
            "nvars": ceg["nvars"],
            "base_clauses": ceg["base_clauses"],
            "seed_cuts": ceg["seed_cuts"],
            "raw_cuts_count": len(raw_cuts),
            "pruned_cuts_count": len(pruned_cuts),
            "extra_cuts": [list(t) for t in pruned_cuts],
            "iters": ceg["iters"],
            "cegar_s": ceg["cegar_s"],
            "cegar_run_s": run_res["wall_s"],
            "cegar_rss_mb": run_res["rss_mb"],
            "prune_s": prune_s,
        }
        save_cache(cache)

        if idx <= 10 or len(pruned_cuts) > 0 or idx % 50 == 0 or idx == len(ordered):
            print(
                f"[{idx}/{len(ordered)}] {lid}: UNSAT raw={len(raw_cuts)} pruned={len(pruned_cuts)} "
                f"cegar={ceg['cegar_s']}s prune={prune_s}s",
                flush=True,
            )

    all_entries = [cache[s.leaf_id] for s in specs]
    assert len(all_entries) == 392 and all(e["done"] for e in all_entries)
    total_raw = sum(e["raw_cuts_count"] for e in all_entries)
    total_pruned = sum(e["pruned_cuts_count"] for e in all_entries)
    over_400 = [(e["leaf_id"], e["pruned_cuts_count"]) for e in all_entries if e["pruned_cuts_count"] > 400]
    top_pruned = sorted(all_entries, key=lambda e: (-e["pruned_cuts_count"], -e["cegar_s"]))[:10]
    elapsed = round(time.monotonic() - t_start, 2)
    summary = {
        "leaves_total": len(all_entries),
        "unsat_count": len(all_entries),
        "sat_count": 0,
        "total_raw_cuts": total_raw,
        "total_pruned_cuts": total_pruned,
        "leaves_with_cuts": sum(1 for e in all_entries if e["pruned_cuts_count"] > 0),
        "leaves_over_400_cuts": over_400,
        "top_10_pruned": [
            {
                "leaf_id": e["leaf_id"],
                "raw": e["raw_cuts_count"],
                "pruned": e["pruned_cuts_count"],
                "cegar_s": e["cegar_s"],
                "prune_s": e["prune_s"],
            }
            for e in top_pruned
        ],
        "wall_s": elapsed,
    }
    with open(os.path.join(P1_DIR, "phase1b_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"[Phase1B] COMPLETE in {elapsed}s: {json.dumps(summary, indent=2)}", flush=True)


if __name__ == "__main__":
    main()
