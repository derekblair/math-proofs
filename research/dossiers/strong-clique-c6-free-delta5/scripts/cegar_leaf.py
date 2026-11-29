#!/usr/bin/env python3
"""
Single-leaf CEGAR worker for D5 batch (executed via run_low_d5.sh 2500).
Uses d5_serializer.py for exact Lean-matching CNF generation, runs incremental
PySAT Cadical195 CEGAR, and outputs JSON result (including extra_cuts).
Does NOT handle pruning/LRAT itself if split across run_low_d5.sh steps;
those are invoked separately through run_low_d5.sh 2500 by d5_harness.py.
"""

import argparse
import json
import os
import sys
import time
from typing import Dict, List, Set, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d5_batch")
sys.path.insert(0, "/workspace/research/STRC6/d5_batch/reenc")

from pysat.solvers import Solver
from d5_serializer import (
    C6Tuple,
    LeafSpec,
    anchor_c6_tuples,
    c6_cut_clause,
    cnf_d5_gen,
    e_var,
    c_var,
    valid_c6_tuple,
)
from checker import verify_witness


def decode_graph_d5(n: int, r0: int, model: List[int]) -> Tuple[List[List[int]], List[Tuple[int, int]], List[Tuple[int, int]]]:
    pos = {l for l in model if l > 0}
    adj: List[List[int]] = [[] for _ in range(n)]
    edges: List[Tuple[int, int]] = []
    clique: List[Tuple[int, int]] = []
    for u in range(n):
        for v in range(u + 1, n):
            if e_var(n, u, v) in pos:
                adj[u].append(v)
                adj[v].append(u)
                edges.append((u, v))
                if u < r0 and not (u < 2 and v >= r0) and c_var(n, u, v) in pos:
                    clique.append((u, v))
    return adj, edges, clique


def find_c6_mitm(n: int, adj: List[List[int]], limit: int = 500) -> List[C6Tuple]:
    """Meet-in-the-middle canonical simple 6-cycle finder (v0 min, v1 < v5)."""
    cycles: List[C6Tuple] = []
    for v0 in range(n - 5):
        paths3: Dict[int, List[Tuple[int, int]]] = {}
        for v1 in adj[v0]:
            if v1 <= v0:
                continue
            for v2 in adj[v1]:
                if v2 <= v0 or v2 == v1:
                    continue
                for v3 in adj[v2]:
                    if v3 <= v0 or v3 == v1 or v3 == v2:
                        continue
                    paths3.setdefault(v3, []).append((v1, v2))
        for v3, plist in paths3.items():
            plen = len(plist)
            if plen < 2:
                continue
            for i in range(plen):
                v1, v2 = plist[i]
                for j in range(i + 1, plen):
                    v5, v4 = plist[j]
                    if v1 != v5 and v1 != v4 and v2 != v5 and v2 != v4:
                        if v1 < v5:
                            cycles.append((v0, v1, v2, v3, v4, v5))
                        else:
                            cycles.append((v0, v5, v4, v3, v2, v1))
                        if len(cycles) >= limit:
                            return cycles
    return cycles


def select_batch(cycles: List[C6Tuple], seen: Set[C6Tuple], max_per_round: int) -> List[C6Tuple]:
    fresh = [c for c in cycles if c not in seen]
    if len(fresh) <= max_per_round:
        return fresh
    used_edges: Set[Tuple[int, int]] = set()
    picked: List[C6Tuple] = []
    rest: List[C6Tuple] = []
    for cyc in fresh:
        ce = [
            (cyc[i], cyc[(i + 1) % 6]) if cyc[i] < cyc[(i + 1) % 6] else (cyc[(i + 1) % 6], cyc[i])
            for i in range(6)
        ]
        if not any(e in used_edges for e in ce):
            picked.append(cyc)
            used_edges.update(ce)
            if len(picked) >= max_per_round:
                return picked
        else:
            rest.append(cyc)
    picked.extend(rest[: max_per_round - len(picked)])
    return picked


def _canon_c6(t: C6Tuple) -> C6Tuple:
    idx = min(range(6), key=lambda i: t[i])
    rot = t[idx:] + t[:idx]
    if rot[1] > rot[5]:
        rot = (rot[0], rot[5], rot[4], rot[3], rot[2], rot[1])
    return rot  # type: ignore[return-value]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--r0", type=int, required=True)
    ap.add_argument("--kind", type=str, required=True, choices=["unsplit", "light", "r10Light"])
    ap.add_argument("--k11", type=int, default=0)
    ap.add_argument("--k10", type=int, default=0)
    ap.add_argument("--k01", type=int, default=0)
    ap.add_argument("--no-t2a", action="store_true")
    ap.add_argument("--D", type=int, default=5)
    ap.add_argument("--T", type=int, default=16)
    ap.add_argument("--max-per-round", type=int, default=50)
    ap.add_argument("--out-json", type=str, required=True)
    args = ap.parse_args()

    spec = LeafSpec(
        n=args.n,
        r0=args.r0,
        kind=args.kind,
        k11=args.k11,
        k10=args.k10,
        k01=args.k01,
        use_t2a=not args.no_t2a,
    )

    t0 = time.monotonic()
    init_cl, nvars = cnf_d5_gen(spec, D=args.D, T=args.T)
    anchors = anchor_c6_tuples(spec)
    seed_count = len(anchors)
    base_count = len(init_cl) - seed_count

    seen: Set[C6Tuple] = set()
    for t in anchors:
        assert valid_c6_tuple(args.n, t), f"Invalid anchor tuple {t}"
        seen.add(_canon_c6(t))

    extra_cuts: List[C6Tuple] = []
    iters = 0

    with Solver(name="cadical195", bootstrap_with=init_cl) as solver:
        while True:
            iters += 1
            if not solver.solve():
                elapsed = time.monotonic() - t0
                res = {
                    "leaf_id": spec.leaf_id,
                    "n": args.n,
                    "r0": args.r0,
                    "kind": args.kind,
                    "k11": args.k11,
                    "k10": args.k10,
                    "k01": args.k01,
                    "use_t2a": spec.use_t2a,
                    "D": args.D,
                    "T": args.T,
                    "status": "UNSAT",
                    "nvars": nvars,
                    "base_clauses": base_count,
                    "seed_cuts": seed_count,
                    "extra_cuts_raw": len(extra_cuts),
                    "extra_cuts": [list(t) for t in extra_cuts],
                    "iters": iters,
                    "cegar_s": round(elapsed, 4),
                }
                with open(args.out_json, "w") as f:
                    json.dump(res, f)
                return

            model = solver.get_model()
            assert model is not None
            adj, edges, clique = decode_graph_d5(args.n, args.r0, model)
            cycs = find_c6_mitm(args.n, adj, limit=args.max_per_round * 10)
            if not cycs:
                elapsed = time.monotonic() - t0
                ok, errs, stats = verify_witness(
                    args.n, args.r0, args.D, args.T, edges, clique,
                    check_hmin_nbhd=False, check_sb1=True, check_sb2=True,
                    check_min_deg=(args.kind in ("light", "r10Light")),
                    expected_profile=(
                        (0, args.D - 1, args.D - 1) if args.kind == "r10Light"
                        else ((args.k11, args.k10, args.k01) if args.kind == "light" else None)
                    ),
                    check_b1_zero=(args.kind == "r10Light"),
                )
                res = {
                    "leaf_id": spec.leaf_id,
                    "n": args.n,
                    "r0": args.r0,
                    "kind": args.kind,
                    "k11": args.k11,
                    "k10": args.k10,
                    "k01": args.k01,
                    "use_t2a": spec.use_t2a,
                    "D": args.D,
                    "T": args.T,
                    "status": "SAT",
                    "witness_verified": ok,
                    "witness_errors": errs,
                    "witness_stats": stats,
                    "edges": [list(e) for e in edges],
                    "clique": [list(e) for e in clique],
                    "iters": iters,
                    "extra_cuts_raw": len(extra_cuts),
                    "cegar_s": round(elapsed, 4),
                }
                with open(args.out_json, "w") as f:
                    json.dump(res, f, indent=2)
                return

            batch = select_batch(cycs, seen, args.max_per_round)
            assert batch, "Model contains C6 already in seen!"
            for cyc in batch:
                seen.add(cyc)
                extra_cuts.append(cyc)
                solver.add_clause(c6_cut_clause(args.n, cyc))


if __name__ == "__main__":
    main()
