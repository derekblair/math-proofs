#!/usr/bin/env python3
"""
Single-leaf CEGAR worker for D6SAT (executed via run_low_d6.sh).
Uses d6_serializer.py + PySAT Cadical195 + d6_checker.verify_witness.
"""

import argparse
import json
import sys
import time
from typing import Dict, List, Set, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d6sat/tools")

from pysat.solvers import Solver
from d6_serializer import (
    C6Tuple,
    LeafSpecD6,
    anchor_c6_tuples_d6,
    c6_cut_clause,
    c_var,
    cnf_d6_gen,
    e_var,
    valid_c6_tuple,
)
from d6_checker import verify_witness


def decode_graph_d6(
    n: int, r0: int, model: List[int]
) -> Tuple[List[List[int]], List[Tuple[int, int]], List[Tuple[int, int]]]:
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


def solve_cegar_leaf(
    spec: LeafSpecD6, D: int = 6, T: int = 21, max_per_round: int = 50
) -> Dict[str, object]:
    t0 = time.monotonic()
    init_cl, nvars = cnf_d6_gen(spec, D=D, T=T)
    anchors = anchor_c6_tuples_d6(spec)
    seed_count = len(anchors)
    base_count = len(init_cl) - seed_count

    seen: Set[C6Tuple] = set()
    for t in anchors:
        assert valid_c6_tuple(spec.n, t), f"Invalid anchor tuple {t}"
        seen.add(_canon_c6(t))

    extra_cuts: List[C6Tuple] = []
    iters = 0

    with Solver(name="cadical195", bootstrap_with=init_cl) as solver:
        while True:
            iters += 1
            if not solver.solve():
                elapsed = time.monotonic() - t0
                return {
                    "leaf_id": spec.leaf_id,
                    "n": spec.n,
                    "r0": spec.r0,
                    "kind": spec.kind,
                    "k11": spec.k11,
                    "k10": spec.k10,
                    "k01": spec.k01,
                    "use_t2m": spec.use_t2m,
                    "D": D,
                    "T": T,
                    "status": "UNSAT",
                    "nvars": nvars,
                    "base_clauses": base_count,
                    "seed_cuts": seed_count,
                    "extra_cuts_raw": len(extra_cuts),
                    "extra_cuts": [list(t) for t in extra_cuts],
                    "iters": iters,
                    "cegar_s": round(elapsed, 4),
                }

            model = solver.get_model()
            assert model is not None
            adj, edges, clique = decode_graph_d6(spec.n, spec.r0, model)
            cycs = find_c6_mitm(spec.n, adj, limit=max_per_round * 10)
            if not cycs:
                elapsed = time.monotonic() - t0
                ok, errs, stats = verify_witness(
                    spec.n, spec.r0, D, T, edges, clique,
                    check_hmin_nbhd=False, check_sb1=True, check_sb2=True,
                    check_min_deg=(spec.kind in ("light", "r12Light")),
                    expected_profile=(
                        (0, D - 1, D - 1) if spec.kind == "r12Light"
                        else ((spec.k11, spec.k10, spec.k01) if spec.kind == "light" else None)
                    ),
                    check_b1_zero=(spec.kind == "r12Light"),
                )
                return {
                    "leaf_id": spec.leaf_id,
                    "n": spec.n,
                    "r0": spec.r0,
                    "kind": spec.kind,
                    "k11": spec.k11,
                    "k10": spec.k10,
                    "k01": spec.k01,
                    "use_t2m": spec.use_t2m,
                    "D": D,
                    "T": T,
                    "status": "SAT",
                    "nvars": nvars,
                    "base_clauses": base_count,
                    "seed_cuts": seed_count,
                    "witness_verified": ok,
                    "witness_errors": errs,
                    "witness_stats": stats,
                    "edges": [list(e) for e in edges],
                    "clique": [list(e) for e in clique],
                    "iters": iters,
                    "extra_cuts_raw": len(extra_cuts),
                    "extra_cuts": [list(t) for t in extra_cuts],
                    "cegar_s": round(elapsed, 4),
                }

            batch = select_batch(cycs, seen, max_per_round)
            assert batch, "Model contains C6 already in seen!"
            for cyc in batch:
                seen.add(cyc)
                extra_cuts.append(cyc)
                solver.add_clause(c6_cut_clause(spec.n, cyc))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--r0", type=int, required=True)
    ap.add_argument("--kind", type=str, required=True, choices=["unsplit", "light", "r12Light"])
    ap.add_argument("--k11", type=int, default=0)
    ap.add_argument("--k10", type=int, default=0)
    ap.add_argument("--k01", type=int, default=0)
    ap.add_argument("--use-t2m", action="store_true")
    ap.add_argument("--D", type=int, default=6)
    ap.add_argument("--T", type=int, default=21)
    ap.add_argument("--max-per-round", type=int, default=50)
    ap.add_argument("--out-json", type=str, required=True)
    args = ap.parse_args()

    spec = LeafSpecD6(
        n=args.n, r0=args.r0, kind=args.kind,
        k11=args.k11, k10=args.k10, k01=args.k01,
        use_t2m=args.use_t2m,
    )
    res = solve_cegar_leaf(spec, D=args.D, T=args.T, max_per_round=args.max_per_round)
    with open(args.out_json, "w") as f:
        json.dump(res, f, indent=2)


if __name__ == "__main__":
    main()
