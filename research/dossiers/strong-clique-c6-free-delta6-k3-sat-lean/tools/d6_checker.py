#!/usr/bin/env python3
"""
Independent brute-force witness verifier and DIMACS/C6-cut auditor for D6SAT.
Mirrors d5_batch/reenc/checker.py cleanly without importing d5_batch.
"""

from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple


def brute_force_find_c6(
    n: int, edges: Set[Tuple[int, int]], find_all: bool = False
) -> List[Tuple[int, int, int, int, int, int]]:
    """Independent brute-force DFS 6-cycle finder (no meet-in-the-middle)."""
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
    check_hmin_nbhd: bool = False,
    check_sb1: bool = True,
    check_sb2: bool = True,
    check_min_deg: bool = False,
    expected_profile: Optional[Tuple[int, int, int]] = None,
    check_b1_zero: bool = False,
) -> Tuple[bool, List[str], Dict[str, object]]:
    """Independently verify every constraint of a C6-free witness."""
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

    nbr: List[Set[int]] = [set() for _ in range(n)]
    for u, v in E:
        nbr[u].add(v)
        nbr[v].add(u)

    if len(C) < T:
        errors.append(f"|C| = {len(C)} < T = {T}")
    if not C.issubset(E):
        errors.append(f"Clique edges not in E: {sorted(C - E)}")

    degs = [len(nbr[v]) for v in range(n)]
    if any(d > D for d in degs):
        errors.append(f"Max degree exceeded: {degs} > {D}")

    C_list = sorted(C)
    for i in range(len(C_list)):
        a, b = C_list[i]
        for j in range(i + 1, len(C_list)):
            x, y = C_list[j]
            if a in (x, y) or b in (x, y):
                continue
            if not any(norm_edge((p, q)) in E for p in (a, b) for q in (x, y)):
                errors.append(f"Non-strong pair in C: {(a, b)} and {(x, y)}")

    c6s = brute_force_find_c6(n, E, find_all=False)
    if c6s:
        errors.append(f"Graph contains C6: {c6s[0]}")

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

    min_r_val = min((len(nbr[u] | nbr[v]) for (u, v) in C), default=0)
    if check_hmin_nbhd:
        for u, v in C:
            ru = len(nbr[u] | nbr[v])
            if ru < r0:
                errors.append(f"hmin_nbhd failed at {(u, v)}: |N(u) U N(v)| = {ru} < {r0}")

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

    if check_sb2:
        for o in range(r0, n - 1):
            v1 = [(s, o) in E for s in range(2, r0)]
            v2 = [(s, o + 1) in E for s in range(2, r0)]
            if v1 < v2:
                errors.append(f"hSB2 failed at o={o}: {v1} < {v2}")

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
    }
    return len(errors) == 0, errors, stats


def parse_cadical_model(out_text: str) -> List[int]:
    """Parse `v ...` solution literals from standalone cadical stdout."""
    lits: List[int] = []
    for line in out_text.splitlines():
        s = line.strip()
        if s.startswith("v ") or s == "v":
            for tok in s.split()[1:]:
                val = int(tok)
                if val != 0:
                    lits.append(val)
    return lits


def audit_final_cnf(
    base_clauses: Sequence[Sequence[int]],
    cnf_path: str,
    edge_var: Dict[Tuple[int, int], int],
    n: int,
    expected_num_vars: int,
) -> Tuple[bool, Dict[str, object]]:
    """Verify DIMACS header, base clause prefix, and valid C6 cuts after prefix."""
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
        deg: Dict[int, List[int]] = {}
        for u, v in cut_edges:
            if not (0 <= u < n and 0 <= v < n) or u == v:
                return False, {"error": f"Cut {cidx} invalid edge {(u, v)}"}
            deg.setdefault(u, []).append(v)
            deg.setdefault(v, []).append(u)
        if len(deg) != 6 or any(len(ns) != 2 for ns in deg.values()):
            return False, {"error": f"Cut {cidx} not 2-regular on 6 vertices: {cut_edges}"}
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
            return False, {"error": f"Cut {cidx} disconnected: {cut_edges}"}

    return True, {
        "header_vars": header_vars,
        "header_clauses": header_cls,
        "base_clauses": nb,
        "c6_cut_clauses": len(cut_clauses),
        "all_cuts_valid_c6": True,
    }
