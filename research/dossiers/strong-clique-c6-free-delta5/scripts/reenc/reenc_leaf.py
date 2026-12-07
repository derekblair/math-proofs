#!/usr/bin/env python3
"""
Independent re-encoder worker + runner for D5 batch (executed via run_low_d5.sh 2500).
Uses d5_batch/reenc/encoder_d5.py (own variable numbering, Totalizer, suffix SB2),
d5_batch/reenc/checker.py (independent brute-force witness verifier + audit_final_cnf),
CaDiCaL binary LRAT (NO -t timeout), and cake_lpr_safe.
"""

import argparse
import hashlib
import json
import os
import sys
import time
from typing import Dict, List, Set, Tuple

sys.path.insert(0, "/workspace/research/STRC6/d5_batch/reenc")

from pysat.solvers import Cadical195
from encoder import EncodedInstance, c6_cut_clause, find_c6_cycles
from encoder_d5 import encode_base, encode_profile_base, profile_anchor_c6_tuples, unsplit_anchor_c6_tuples
from checker import audit_final_cnf, verify_witness
from run_reenc import _canonical_c6, decode_model, select_c6_batch, write_dimacs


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
    ap.add_argument("--max-per-round", type=int, default=100)
    ap.add_argument("--cnf-out", type=str, required=True)
    ap.add_argument("--json-out", type=str, required=True)
    args = ap.parse_args()

    t0 = time.monotonic()
    use_t2a = not args.no_t2a
    if args.kind == "unsplit":
        enc = encode_base(
            n=args.n, r0=args.r0, D=args.D, T=args.T,
            include_hmin_nbhd=False, include_sb1=True, include_sb2=True,
        )
        seed_cycles = unsplit_anchor_c6_tuples(args.n, args.r0, use_t2a=use_t2a)
    elif args.kind == "light":
        enc = encode_profile_base(
            n=args.n, r0=args.r0, D=args.D, T=args.T,
            k11=args.k11, k10=args.k10, k01=args.k01,
            include_hmin_nbhd=False, r10_b1zero=False,
        )
        seed_cycles = profile_anchor_c6_tuples(
            args.n, args.r0, args.k11, args.k10, args.k01, use_t2a=use_t2a
        )
    elif args.kind == "r10Light":
        enc = encode_profile_base(
            n=args.n, r0=args.r0, D=args.D, T=args.T,
            k11=0, k10=args.D - 1, k01=args.D - 1,
            include_hmin_nbhd=False, r10_b1zero=True,
        )
        seed_cycles = profile_anchor_c6_tuples(
            args.n, args.r0, 0, args.D - 1, args.D - 1, use_t2a=use_t2a
        )
    else:
        raise ValueError(args.kind)

    seen_cycles: Set[Tuple[int, int, int, int, int, int]] = set()
    cut_clauses: List[List[int]] = []
    for cyc in seed_cycles:
        can = _canonical_c6(cyc)
        if can not in seen_cycles:
            seen_cycles.add(can)
            cut_clauses.append(c6_cut_clause(enc, cyc))

    num_seed = len(cut_clauses)
    init_clauses = enc.clauses + cut_clauses
    rounds = 0
    with Cadical195(bootstrap_with=init_clauses) as solver:
        while True:
            rounds += 1
            if not solver.solve():
                cegar_s = time.monotonic() - t0
                os.makedirs(os.path.dirname(args.cnf_out), exist_ok=True)
                write_dimacs(args.cnf_out, enc.num_vars, enc.clauses + cut_clauses)
                audit_ok, audit_info = audit_final_cnf(
                    enc.clauses, args.cnf_out, enc.edge_var, enc.n, enc.num_vars
                )
                if not audit_ok:
                    raise RuntimeError(f"audit_final_cnf failed: {audit_info}")
                res = {
                    "status": "UNSAT",
                    "n": args.n, "r0": args.r0, "kind": args.kind,
                    "k11": args.k11, "k10": args.k10, "k01": args.k01,
                    "use_t2a": use_t2a, "D": args.D, "T": args.T,
                    "base_vars": enc.num_vars,
                    "base_clauses": len(enc.clauses),
                    "seed_c6_cuts": num_seed,
                    "cegar_added_c6_cuts": len(cut_clauses) - num_seed,
                    "num_c6_cuts": len(cut_clauses),
                    "rounds": rounds,
                    "cegar_s": round(cegar_s, 4),
                    "audit": audit_info,
                }
                with open(args.json_out, "w") as f:
                    json.dump(res, f)
                return

            model = solver.get_model()
            assert model is not None
            edges, clique = decode_model(enc, model)
            cycles = find_c6_cycles(enc.n, edges, limit=args.max_per_round * 10)
            if not cycles:
                cegar_s = time.monotonic() - t0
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
                    "status": "SAT",
                    "n": args.n, "r0": args.r0, "kind": args.kind,
                    "k11": args.k11, "k10": args.k10, "k01": args.k01,
                    "use_t2a": use_t2a, "D": args.D, "T": args.T,
                    "witness_verified": ok,
                    "witness_errors": errs,
                    "witness_stats": stats,
                    "edges": sorted([list(e) for e in edges]),
                    "clique": sorted([list(e) for e in clique]),
                    "rounds": rounds,
                    "cegar_s": round(cegar_s, 4),
                }
                with open(args.json_out, "w") as f:
                    json.dump(res, f, indent=2)
                return

            batch = select_c6_batch(cycles, seen_cycles, args.max_per_round)
            assert batch, "Model contains already blocked C6!"
            for cyc in batch:
                seen_cycles.add(cyc)
                cl = c6_cut_clause(enc, cyc)
                cut_clauses.append(cl)
                solver.add_clause(cl)


if __name__ == "__main__":
    main()
