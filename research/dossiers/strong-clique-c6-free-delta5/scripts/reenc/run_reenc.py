#!/usr/bin/env python3
"""
Runner for independent re-encode checks under STRC6/d5_reenc/.
Runs lazy C6 CEGAR with PySAT Cadical195; for SAT results verifies the decoded
graph with the separate brute-force checker; for UNSAT results emits the final
static DIMACS CNF, audits every C6 cut clause, produces a binary LRAT proof via
CaDiCaL, and verifies it via cake_lpr_safe.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from typing import Dict, List, Set, Tuple

from pysat.solvers import Cadical195

from checker import audit_final_cnf, verify_witness
from encoder import (
    EncodedInstance,
    anchor_edge_c6_tuples,
    c6_cut_clause,
    encode_base,
    find_c6_cycles,
)

CADICAL_BIN = "/workspace/tools/sms/cadical_sms/build/cadical"
CAKE_LPR_BIN = "/workspace/tools/cake_lpr/cake_lpr_safe"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def write_dimacs(path: str, num_vars: int, clauses: List[List[int]]) -> None:
    with open(path, "w") as f:
        f.write(f"p cnf {num_vars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(str(x) for x in cl) + " 0\n")


def select_c6_batch(
    cycles: List[Tuple[int, int, int, int, int, int]],
    seen: Set[Tuple[int, int, int, int, int, int]],
    max_per_round: int,
) -> List[Tuple[int, int, int, int, int, int]]:
    """
    Pick up to `max_per_round` new canonical 6-cycles, prioritizing edge-disjoint
    ones first so a single round breaks independent cycles cleanly.
    """
    fresh = [c for c in cycles if c not in seen]
    if len(fresh) <= max_per_round:
        return fresh

    used_edges: Set[Tuple[int, int]] = set()
    picked: List[Tuple[int, int, int, int, int, int]] = []
    rest: List[Tuple[int, int, int, int, int, int]] = []

    for cyc in fresh:
        ce = [
            (cyc[i], cyc[(i + 1) % 6])
            if cyc[i] < cyc[(i + 1) % 6]
            else (cyc[(i + 1) % 6], cyc[i])
            for i in range(6)
        ]
        if not any(e in used_edges for e in ce):
            picked.append(cyc)
            used_edges.update(ce)
            if len(picked) >= max_per_round:
                return picked
        else:
            rest.append(cyc)

    need = max_per_round - len(picked)
    picked.extend(rest[:need])
    return picked


def decode_model(
    enc: EncodedInstance, model: List[int]
) -> Tuple[Set[Tuple[int, int]], Set[Tuple[int, int]]]:
    pos = {lit for lit in model if lit > 0}
    edges = {e for e, v in enc.edge_var.items() if v in pos}
    clique = {e for e, v in enc.clique_var.items() if v in pos}
    return edges, clique


def _canonical_c6(
    cyc: Tuple[int, int, int, int, int, int],
) -> Tuple[int, int, int, int, int, int]:
    idx = min(range(6), key=lambda i: cyc[i])
    rot = cyc[idx:] + cyc[:idx]
    if rot[1] > rot[5]:
        rot = (rot[0], rot[5], rot[4], rot[3], rot[2], rot[1])
    return rot


def solve_cegar(
    enc: EncodedInstance,
    seed_cycles: List[Tuple[int, int, int, int, int, int]] = (),
    max_per_round: int = 100,
    max_rounds: int = 10000,
    time_limit: float = 110.0,
) -> Dict[str, object]:
    t0 = time.monotonic()
    seen_cycles: Set[Tuple[int, int, int, int, int, int]] = set()
    cut_cycles: List[Tuple[int, int, int, int, int, int]] = []
    cut_clauses: List[List[int]] = []

    for cyc in seed_cycles:
        can = _canonical_c6(cyc)
        if can not in seen_cycles:
            seen_cycles.add(can)
            cut_cycles.append(can)
            cut_clauses.append(c6_cut_clause(enc, can))

    num_seed = len(cut_clauses)
    init_clauses = enc.clauses + cut_clauses

    with Cadical195(bootstrap_with=init_clauses) as solver:
        for rnd in range(1, max_rounds + 1):
            elapsed = time.monotonic() - t0
            if elapsed > time_limit:
                return {
                    "status": "TIMEOUT",
                    "rounds": rnd - 1,
                    "seed_cuts": num_seed,
                    "cegar_added_cuts": len(cut_clauses) - num_seed,
                    "num_cuts": len(cut_clauses),
                    "cegar_wall_sec": round(elapsed, 4),
                }
            sat = solver.solve()
            if not sat:
                elapsed = time.monotonic() - t0
                return {
                    "status": "UNSAT",
                    "rounds": rnd,
                    "seed_cuts": num_seed,
                    "cegar_added_cuts": len(cut_clauses) - num_seed,
                    "num_cuts": len(cut_clauses),
                    "cegar_wall_sec": round(elapsed, 4),
                    "cut_cycles": cut_cycles,
                    "cut_clauses": cut_clauses,
                }
            model = solver.get_model()
            assert model is not None
            edges, clique = decode_model(enc, model)
            cycles = find_c6_cycles(enc.n, edges, limit=max_per_round * 10)
            if not cycles:
                elapsed = time.monotonic() - t0
                return {
                    "status": "SAT",
                    "rounds": rnd,
                    "seed_cuts": num_seed,
                    "cegar_added_cuts": len(cut_clauses) - num_seed,
                    "num_cuts": len(cut_clauses),
                    "cegar_wall_sec": round(elapsed, 4),
                    "edges": sorted(edges),
                    "clique": sorted(clique),
                }
            batch = select_c6_batch(cycles, seen_cycles, max_per_round)
            assert batch, "Model contains a C6 that was already blocked!"
            for cyc in batch:
                seen_cycles.add(cyc)
                cut_cycles.append(cyc)
                cl = c6_cut_clause(enc, cyc)
                cut_clauses.append(cl)
                solver.add_clause(cl)

    return {
        "status": "MAX_ROUNDS",
        "rounds": max_rounds,
        "seed_cuts": num_seed,
        "cegar_added_cuts": len(cut_clauses) - num_seed,
        "num_cuts": len(cut_clauses),
        "cegar_wall_sec": round(time.monotonic() - t0, 4),
    }


def certify_unsat(
    enc: EncodedInstance,
    cut_clauses: List[List[int]],
    scratch_prefix: str,
) -> Dict[str, object]:
    for tool in (CADICAL_BIN, CAKE_LPR_BIN):
        if not os.path.isfile(tool) or not os.access(tool, os.X_OK):
            raise FileNotFoundError(f"Required certification tool missing: {tool}")

    parent = os.path.dirname(scratch_prefix)
    if parent:
        os.makedirs(parent, exist_ok=True)
    cnf_path = f"{scratch_prefix}.cnf"
    lrat_path = f"{scratch_prefix}.lrat"
    final_clauses = enc.clauses + cut_clauses
    write_dimacs(cnf_path, enc.num_vars, final_clauses)

    audit_ok, audit_info = audit_final_cnf(
        enc.clauses, cnf_path, enc.edge_var, enc.n, enc.num_vars
    )
    if not audit_ok:
        raise RuntimeError(f"Final CNF cut audit failed: {audit_info}")

    t_cad = time.monotonic()
    cad = subprocess.run(
        [CADICAL_BIN, "-q", "--lrat=true", "--binary=true", cnf_path, lrat_path],
        capture_output=True,
        text=True,
    )
    cad_sec = time.monotonic() - t_cad
    if cad.returncode != 20 or "s UNSATISFIABLE" not in cad.stdout:
        raise RuntimeError(
            f"CaDiCaL expected rc=20 & 's UNSATISFIABLE', got rc={cad.returncode}: "
            f"stdout={cad.stdout!r}, stderr={cad.stderr!r}"
        )

    t_cake = time.monotonic()
    ck_out_path = f"{scratch_prefix}.cake.out"
    ck_err_path = f"{scratch_prefix}.cake.err"
    with open(ck_out_path, "w") as fout, open(ck_err_path, "w") as ferr:
        proc = subprocess.Popen(
            [CAKE_LPR_BIN, cnf_path, lrat_path], stdout=fout, stderr=ferr
        )
        _, wait_status, rusage = os.wait4(proc.pid, 0)
    cake_sec = time.monotonic() - t_cake
    cake_rc = os.waitstatus_to_exitcode(wait_status)
    cake_rss_mb = round(rusage.ru_maxrss / 1024.0, 2)
    with open(ck_out_path) as fout:
        cake_stdout = fout.read().strip()
    with open(ck_err_path) as ferr:
        cake_stderr = ferr.read().strip()
    for p in (ck_out_path, ck_err_path):
        try:
            os.remove(p)
        except OSError:
            pass

    if cake_rc != 0 or not cake_stdout.endswith("s VERIFIED UNSAT"):
        raise RuntimeError(
            f"cake_lpr failed: rc={cake_rc}, stdout={cake_stdout!r}, stderr={cake_stderr!r}"
        )

    return {
        "cnf_path": cnf_path,
        "cnf_sha256": sha256_file(cnf_path),
        "cnf_bytes": os.path.getsize(cnf_path),
        "lrat_path": lrat_path,
        "lrat_sha256": sha256_file(lrat_path),
        "lrat_bytes": os.path.getsize(lrat_path),
        "lrat_mb": round(os.path.getsize(lrat_path) / (1 << 20), 3),
        "audit": audit_info,
        "cadical_rc": cad.returncode,
        "cadical_wall_sec": round(cad_sec, 4),
        "cake_lpr_rc": cake_rc,
        "cake_lpr_stdout": cake_stdout,
        "cake_lpr_stderr": cake_stderr,
        "cake_lpr_wall_sec": round(cake_sec, 4),
        "cake_lpr_rss_mb": cake_rss_mb,
        "certified": True,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--r0", type=int, required=True)
    ap.add_argument("--D", type=int, required=True)
    ap.add_argument("--T", type=int, required=True)
    ap.add_argument("--no-hmin-nbhd", action="store_true")
    ap.add_argument("--no-sb1", action="store_true")
    ap.add_argument("--no-sb2", action="store_true")
    ap.add_argument("--seed-anchor-c6", action="store_true")
    ap.add_argument("--max-per-round", type=int, default=100)
    ap.add_argument("--time-limit", type=float, default=105.0)
    ap.add_argument("--out-prefix", type=str, required=True)
    ap.add_argument("--scratch-prefix", type=str, default=None)
    ap.add_argument("--certify", action="store_true")
    args = ap.parse_args()

    t_enc = time.monotonic()
    enc = encode_base(
        n=args.n,
        r0=args.r0,
        D=args.D,
        T=args.T,
        include_hmin_nbhd=not args.no_hmin_nbhd,
        include_sb1=not args.no_sb1,
        include_sb2=not args.no_sb2,
    )
    seed_cycles = anchor_edge_c6_tuples(args.n, args.r0) if args.seed_anchor_c6 else []
    enc_sec = time.monotonic() - t_enc

    res = solve_cegar(
        enc,
        seed_cycles=seed_cycles,
        max_per_round=args.max_per_round,
        time_limit=args.time_limit,
    )

    summary: Dict[str, object] = {
        "params": {"n": args.n, "r0": args.r0, "D": args.D, "T": args.T},
        "options": {**enc.options, "seed_anchor_c6": args.seed_anchor_c6},
        "base_vars": enc.num_vars,
        "base_clauses": len(enc.clauses),
        "clause_counts": enc.clause_counts,
        "encode_wall_sec": round(enc_sec, 4),
        "status": res["status"],
        "cegar_rounds": res["rounds"],
        "seed_c6_cuts": res["seed_cuts"],
        "cegar_added_c6_cuts": res["cegar_added_cuts"],
        "num_c6_cuts": res["num_cuts"],
        "cegar_wall_sec": res["cegar_wall_sec"],
    }

    if res["status"] == "SAT":
        edges = [tuple(e) for e in res["edges"]]
        clique = [tuple(e) for e in res["clique"]]
        ok, errs, stats = verify_witness(
            args.n,
            args.r0,
            args.D,
            args.T,
            edges,
            clique,
            check_hmin_nbhd=not args.no_hmin_nbhd,
            check_sb1=not args.no_sb1,
            check_sb2=not args.no_sb2,
        )
        summary["witness_verified"] = ok
        summary["witness_errors"] = errs
        summary["witness_stats"] = stats
        summary["edges"] = [list(e) for e in edges]
        summary["clique"] = [list(e) for e in clique]
        if not ok:
            print(json.dumps(summary, indent=2))
            sys.exit(1)

    elif res["status"] == "UNSAT" and args.certify:
        scratch_prefix = args.scratch_prefix or args.out_prefix
        cert = certify_unsat(enc, res["cut_clauses"], scratch_prefix)
        summary["certification"] = cert

    out_json = f"{args.out_prefix}_result.json"
    with open(out_json, "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
