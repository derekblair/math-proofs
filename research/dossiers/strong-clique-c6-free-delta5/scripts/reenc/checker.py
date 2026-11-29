#!/usr/bin/env python3
"""
Completely separate brute-force witness verifier, DIMACS/C6-cut auditor,
and exhaustive unit tests for our independent encoder primitives.
"""

import random
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from encoder import (
    VarPool,
    build_totalizer,
    encode_lex_ge_suffix,
    find_c6_cycles,
)


def brute_force_find_c6(
    n: int, edges: Set[Tuple[int, int]], find_all: bool = False
) -> List[Tuple[int, int, int, int, int, int]]:
    """
    Independent brute-force DFS 6-cycle finder (no meet-in-the-middle).
    Finds canonical 6-cycles (v0, v1, v2, v3, v4, v5) with v0 = min and v1 < v5.
    """
    adj = [[False] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = True
        adj[v][u] = True

    found: List[Tuple[int, int, int, int, int, int]] = []
    for v0 in range(n):
        for v1 in range(v0 + 1, n):
            if not adj[v0][v1]:
                continue
            for v2 in range(v0 + 1, n):
                if v2 == v1 or not adj[v1][v2]:
                    continue
                for v3 in range(v0 + 1, n):
                    if v3 == v1 or v3 == v2 or not adj[v2][v3]:
                        continue
                    for v4 in range(v0 + 1, n):
                        if v4 in (v1, v2, v3) or not adj[v3][v4]:
                            continue
                        for v5 in range(v1 + 1, n):
                            if v5 in (v2, v3, v4):
                                continue
                            if adj[v4][v5] and adj[v5][v0]:
                                found.append((v0, v1, v2, v3, v4, v5))
                                if not find_all:
                                    return found
    return found


def verify_witness(
    n: int,
    r0: int,
    D: int,
    T: int,
    edges: Iterable[Tuple[int, int]],
    clique: Iterable[Tuple[int, int]],
    check_hmin_nbhd: bool = True,
    check_sb1: bool = True,
    check_sb2: bool = True,
    check_min_deg: bool = False,
    expected_profile: Optional[Tuple[int, int, int]] = None,
    check_b1_zero: bool = False,
) -> Tuple[bool, List[str], Dict[str, object]]:
    """
    Independently verify EVERY constraint of a C6-free ReducedWitness / SortedWitness.
    Returns `(ok, errors, stats)`.
    """
    errors: List[str] = []

    def norm_edge(e: Tuple[int, int]) -> Tuple[int, int]:
        u, v = e
        return (u, v) if u < v else (v, u)

    E: Set[Tuple[int, int]] = set()
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            errors.append(f"Invalid graph edge: {(u, v)}")
        else:
            E.add(norm_edge((u, v)))

    C: Set[Tuple[int, int]] = set()
    for u, v in clique:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            errors.append(f"Invalid clique edge: {(u, v)}")
        else:
            C.add(norm_edge((u, v)))

    # Neighbor sets
    nbr: List[Set[int]] = [set() for _ in range(n)]
    for u, v in E:
        nbr[u].add(v)
        nbr[v].add(u)

    # 1. Basic clique checks
    if len(C) < T:
        errors.append(f"|C| = {len(C)} < T = {T}")
    if not C.issubset(E):
        errors.append(f"Clique edges not in E: {sorted(C - E)}")

    # 2. Max degree <= D
    degs = [len(nbr[v]) for v in range(n)]
    if any(d > D for d in degs):
        errors.append(f"Max degree exceeded: {degs} > {D}")

    # 3. Pairwise strong clique (distance <= 2 in L(G), i.e., share vertex or edge between endpoints)
    C_list = sorted(C)
    for i in range(len(C_list)):
        a, b = C_list[i]
        for j in range(i + 1, len(C_list)):
            x, y = C_list[j]
            if a in (x, y) or b in (x, y):
                continue
            if not any(norm_edge((p, q)) in E for p in (a, b) for q in (x, y)):
                errors.append(f"Non-strong pair in C: {(a, b)} and {(x, y)}")

    # 4. Subgraph C6-free (independent brute-force DFS)
    c6s = brute_force_find_c6(n, E, find_all=False)
    if c6s:
        errors.append(f"Graph contains C6: {c6s[0]}")

    # 5. ReducedWitness layout constraints
    if (0, 1) not in C:
        errors.append("Anchor (0, 1) not in C")
    for s in range(2, r0):
        if (0, s) not in E and (1, s) not in E:
            errors.append(f"hR0_in failed at s={s}")
    for o in range(r0, n):
        if (0, o) in E or (1, o) in E:
            errors.append(f"hR0_out failed at o={o}")
    for u, v in C:
        if u >= r0 and v >= r0:
            errors.append(f"hall_meet_R0 failed at {(u, v)}")
    for v in range(n):
        if not any(v in e for e in C):
            errors.append(f"hvertex_min failed at v={v}")
    for o in range(r0, n):
        if not any((s, o) in C for s in range(2, r0)):
            errors.append(f"houtside_to_S failed at o={o}")

    # 6. hmin_nbhd: for all (u, v) in C, |N(u) U N(v)| >= r0
    min_r_val = min((len(nbr[u] | nbr[v]) for (u, v) in C), default=0)
    if check_hmin_nbhd:
        for u, v in C:
            ru = len(nbr[u] | nbr[v])
            if ru < r0:
                errors.append(f"hmin_nbhd failed at {(u, v)}: |N(u) U N(v)| = {ru} < {r0}")

    # 7. SB1 on S
    if check_sb1:
        for s in range(2, r0 - 1):
            a0 = (0, s) in E
            b0 = (0, s + 1) in E
            a1 = (1, s) in E
            b1 = (1, s + 1) in E
            if b0 and not a0:
                errors.append(f"hSB1_0 failed at s={s}")
            if a0 and b0 and b1 and not a1:
                errors.append(f"hSB1_1 failed at s={s}")

    # 8. SB2 on O
    if check_sb2:
        for o in range(r0, n - 1):
            v1 = [(s, o) in E for s in range(2, r0)]
            v2 = [(s, o + 1) in E for s in range(2, r0)]
            if v1 < v2:
                errors.append(f"hSB2 failed at o={o}: {v1} < {v2}")

    # Compute ReducedWitness6 diagnostics (informational)
    cdeg = [sum(1 for e in C if v in e) for v in range(n)]
    hseed_orient_ok = cdeg[1] <= cdeg[0]
    hmax_sigmaC_ok = all(
        (cdeg[u] + cdeg[v] <= cdeg[0] + cdeg[1])
        for (u, v) in C
        if len(nbr[u] | nbr[v]) == r0
    )
    k11 = sum(1 for s in range(2, r0) if (0, s) in E and (1, s) in E)
    k10 = sum(1 for s in range(2, r0) if (0, s) in E and (1, s) not in E)
    k01 = sum(1 for s in range(2, r0) if (0, s) not in E and (1, s) in E)

    if check_min_deg:
        d_min = max(1, r0 - D)
        for v in range(n):
            if degs[v] < d_min:
                errors.append(f"min_deg failed at v={v}: deg={degs[v]} < {d_min}")
    if expected_profile is not None:
        if (k11, k10, k01) != tuple(expected_profile):
            errors.append(f"profile mismatch: got {(k11, k10, k01)} != {tuple(expected_profile)}")
    if check_b1_zero:
        for u, v in C:
            cn = nbr[u] & nbr[v]
            if cn:
                errors.append(f"b1Zero failed at {(u, v)}: common neighbors {sorted(cn)}")

    stats: Dict[str, object] = {
        "n": n,
        "r0": r0,
        "D": D,
        "T": T,
        "num_edges": len(E),
        "clique_size": len(C),
        "degrees": degs,
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "min_r_over_C": min_r_val,
        "anchor_r": len(nbr[0] | nbr[1]),
        "profile_k11_k10_k01": [k11, k10, k01],
        "clique_degrees": cdeg,
        "hseed_orient_holds": hseed_orient_ok,
        "hmax_sigmaC_holds": hmax_sigmaC_ok,
    }
    return len(errors) == 0, errors, stats


def audit_final_cnf(
    base_clauses: Sequence[Sequence[int]],
    cnf_path: str,
    edge_var: Dict[Tuple[int, int], int],
    n: int,
    expected_num_vars: int,
) -> Tuple[bool, Dict[str, object]]:
    """
    Independently parse the final DIMACS CNF file from disk and certify that:
      1. Header matches exact variable & clause counts and all literals are valid.
      2. The prefix of length `len(base_clauses)` matches `base_clauses` identically.
      3. Every single clause after the base encoding is a 6-literal clause
         `[-E(v0,v1), ..., -E(v5,v0)]` blocking a genuine simple 6-cycle on
         6 pairwise distinct vertices in `0..n-1`.
    """
    var_to_edge: Dict[int, Tuple[int, int]] = {v: k for k, v in edge_var.items()}
    header_vars: Optional[int] = None
    header_cls: Optional[int] = None
    parsed: List[List[int]] = []

    with open(cnf_path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p cnf "):
                parts = s.split()
                header_vars = int(parts[2])
                header_cls = int(parts[3])
                continue
            lits = [int(x) for x in s.split()]
            if not lits or lits[-1] != 0:
                return False, {"error": f"Malformed clause line: {s}"}
            parsed.append(lits[:-1])

    if header_vars != expected_num_vars:
        return False, {"error": f"Header vars {header_vars} != {expected_num_vars}"}
    if header_cls != len(parsed):
        return False, {"error": f"Header clauses {header_cls} != actual {len(parsed)}"}

    for idx, cl in enumerate(parsed):
        for lit in cl:
            if lit == 0 or abs(lit) > expected_num_vars:
                return False, {"error": f"Invalid literal {lit} in clause {idx}"}

    nb = len(base_clauses)
    if len(parsed) < nb:
        return False, {"error": f"Final CNF has {len(parsed)} < {nb} base clauses"}

    for idx in range(nb):
        if parsed[idx] != list(base_clauses[idx]):
            return False, {"error": f"Base clause mismatch at index {idx}"}

    cut_clauses = parsed[nb:]
    for cidx, cl in enumerate(cut_clauses):
        if len(cl) != 6:
            return False, {"error": f"Cut {cidx} has length {len(cl)} != 6"}
        cut_edges: List[Tuple[int, int]] = []
        for lit in cl:
            if lit >= 0:
                return False, {"error": f"Cut {cidx} has positive literal {lit}"}
            var = -lit
            if var not in var_to_edge:
                return False, {"error": f"Cut {cidx} references non-edge var {var}"}
            cut_edges.append(var_to_edge[var])
        if len(set(cut_edges)) != 6:
            return False, {"error": f"Cut {cidx} has duplicate edges: {cut_edges}"}
        # Check that these 6 undirected edges form a single connected 2-regular graph (a C6)
        deg: Dict[int, List[int]] = {}
        for u, v in cut_edges:
            if not (0 <= u < n and 0 <= v < n) or u == v:
                return False, {"error": f"Cut {cidx} invalid edge {(u, v)}"}
            deg.setdefault(u, []).append(v)
            deg.setdefault(v, []).append(u)
        if len(deg) != 6 or any(len(ns) != 2 for ns in deg.values()):
            return False, {"error": f"Cut {cidx} not 2-regular on 6 vertices: {cut_edges}"}
        # Verify single connected component (not two triangles!)
        start = next(iter(deg))
        seen = {start}
        stack = [start]
        while stack:
            cur = stack.pop()
            for nxt in deg[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        if len(seen) != 6:
            return False, {"error": f"Cut {cidx} disconnected (e.g. two K3s): {cut_edges}"}

    return True, {
        "header_vars": header_vars,
        "header_clauses": header_cls,
        "base_clauses": nb,
        "c6_cut_clauses": len(cut_clauses),
        "all_cuts_valid_c6": True,
    }


def _sat_with_pysat(clauses: List[List[int]], assumptions: List[int]) -> bool:
    from pysat.solvers import Cadical195

    with Cadical195(bootstrap_with=clauses) as s:
        return s.solve(assumptions=assumptions)


def run_unit_tests() -> None:
    """Exhaustive self-tests for totalizer, lex-ge, C6 finders, and witness verifier."""
    from pysat.solvers import Cadical195

    # 1. Test build_totalizer exhaustively for m in 1..6, cap in 1..m+1, all modes
    for m in range(1, 7):
        for cap in range(1, m + 2):
            for mode in ("forward", "backward", "both"):
                pool = VarPool()
                in_vars = [pool.new_var() for _ in range(m)]
                outs, cls = build_totalizer(pool, in_vars, cap=cap, mode=mode)
                assert len(outs) == min(m, cap)
                with Cadical195(bootstrap_with=cls) as solver:
                    for mask in range(1 << m):
                        cnt = mask.bit_count()
                        assump = [
                            in_vars[i] if (mask >> i) & 1 else -in_vars[i]
                            for i in range(m)
                        ]
                        # Every input assignment must be extendable with exact output values
                        exact_out = [
                            outs[k - 1] if cnt >= k else -outs[k - 1]
                            for k in range(1, len(outs) + 1)
                        ]
                        assert solver.solve(assumptions=assump + exact_out), (
                            f"Soundness fail m={m} cap={cap} mode={mode} mask={mask}"
                        )
                        for k in range(1, len(outs) + 1):
                            if mode in ("forward", "both") and cnt >= k:
                                assert not solver.solve(
                                    assumptions=assump + [-outs[k - 1]]
                                ), f"Forward fail m={m} cap={cap} k={k} mask={mask}"
                            if mode in ("backward", "both") and cnt < k:
                                assert not solver.solve(
                                    assumptions=assump + [outs[k - 1]]
                                ), f"Backward fail m={m} cap={cap} k={k} mask={mask}"

    # 2. Test encode_lex_ge_suffix exhaustively for m in 1..5
    for m in range(1, 6):
        pool = VarPool()
        xs = [pool.new_var() for _ in range(m)]
        ys = [pool.new_var() for _ in range(m)]
        cls = encode_lex_ge_suffix(pool, xs, ys)
        with Cadical195(bootstrap_with=cls) as solver:
            for xm in range(1 << m):
                for ym in range(1 << m):
                    xv = [(xm >> (m - 1 - i)) & 1 for i in range(m)]
                    yv = [(ym >> (m - 1 - i)) & 1 for i in range(m)]
                    assump = [
                        xs[i] if xv[i] else -xs[i] for i in range(m)
                    ] + [ys[i] if yv[i] else -ys[i] for i in range(m)]
                    got = solver.solve(assumptions=assump)
                    want = xv >= yv
                    assert got == want, f"lex_ge fail m={m} xv={xv} yv={yv}"

    # 3. Test C6 finders (meet-in-the-middle vs brute-force DFS)
    # K6 has 6!/12 = 60 simple 6-cycles
    k6_edges = {(u, v) for u in range(6) for v in range(u + 1, 6)}
    c_mitm = set(find_c6_cycles(6, k6_edges))
    c_bf = set(brute_force_find_c6(6, k6_edges, find_all=True))
    assert len(c_mitm) == 60 and c_mitm == c_bf

    # Petersen graph has 10 6-cycles
    pet_edges = set()
    for i in range(5):
        pet_edges.add((min(i, (i + 1) % 5), max(i, (i + 1) % 5)))
        pet_edges.add((i, i + 5))
        a, b = 5 + i, 5 + (i + 2) % 5
        pet_edges.add((min(a, b), max(a, b)))
    c_pet_m = set(find_c6_cycles(10, pet_edges))
    c_pet_b = set(brute_force_find_c6(10, pet_edges, find_all=True))
    assert len(c_pet_m) == 10 and c_pet_m == c_pet_b

    # Random graphs cross-check
    rng = random.Random(20261128)
    for _ in range(15):
        n_r = 12
        e_r = {
            (u, v)
            for u in range(n_r)
            for v in range(u + 1, n_r)
            if rng.random() < 0.35
        }
        assert set(find_c6_cycles(n_r, e_r)) == set(
            brute_force_find_c6(n_r, e_r, find_all=True)
        )

    # 4. Test verify_witness on hairy K5: (n=10, r0=6, D=5, T=15)
    #    K5 on {0, 2, 3, 4, 5}, leaves: 1 attached to 0; 6,7,8,9 attached to 2,3,4,5
    hk5_edges = set()
    k5_verts = [0, 2, 3, 4, 5]
    for i in range(len(k5_verts)):
        for j in range(i + 1, len(k5_verts)):
            u, v = k5_verts[i], k5_verts[j]
            hk5_edges.add((min(u, v), max(u, v)))
    hk5_edges.add((0, 1))
    for idx, s in enumerate([2, 3, 4, 5]):
        hk5_edges.add((s, 6 + idx))
    ok, errs, st = verify_witness(10, 6, 5, 15, hk5_edges, hk5_edges)
    assert ok, f"Hairy K5 failed verify_witness: {errs}"
    assert st["clique_size"] == 15 and st["hseed_orient_holds"] and st["hmax_sigmaC_holds"]

    # Negative check: adding edge (6, 7) creates a C6: 0-2-6-7-3-4-0!
    hk5_bad = set(hk5_edges) | {(6, 7)}
    ok_bad, errs_bad, _ = verify_witness(10, 6, 5, 15, hk5_bad, hk5_edges)
    assert not ok_bad and any("C6" in e for e in errs_bad), f"Missed C6: {errs_bad}"

    print("ALL UNIT TESTS PASSED (totalizer, lex_ge, C6 finders, verify_witness).")


if __name__ == "__main__":
    run_unit_tests()
