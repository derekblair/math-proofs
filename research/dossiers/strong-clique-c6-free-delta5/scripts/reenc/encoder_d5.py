#!/usr/bin/env python3
"""
Extended independent re-encoder (copied & extended from STRC6/d5_reenc/encoder.py).
Preserves VarPool, build_totalizer, encode_lex_ge_suffix, encode_base, find_c6_cycles,
and c6_cut_clause completely intact, adding support for critique-approved D5 modes:
- unsplit (T1 + optional T2a)
- light (profile (k11, k10, k01) + Totalizer deg >= max(1, r0 - D) + T1/T2a/T2b)
- r10Light (profile (0, 4, 4) + Totalizer deg >= 5 + b1Zero + T1/T2a/T2b)
"""

from typing import List, Tuple
from encoder import (
    EncodedInstance,
    VarPool,
    _is_forbidden_edge,
    anchor_edge_c6_tuples,
    build_totalizer,
    c6_cut_clause,
    encode_base,
    encode_lex_ge_suffix,
    find_c6_cycles,
)


def encode_profile_base(
    n: int,
    r0: int,
    D: int,
    T: int,
    k11: int,
    k10: int,
    k01: int,
    include_hmin_nbhd: bool = False,
    r10_b1zero: bool = False,
) -> EncodedInstance:
    """
    Independent Totalizer + suffix-SB2 encoding for profile-split D5 witness:
    adds profile unit clauses, Totalizer minimum-degree >= max(1, r0 - D),
    and (optionally for r0 = 2*D) b1Zero triangle-free clauses on clique edges.
    """
    assert k11 + k10 + k01 == r0 - 2
    assert k11 + k10 <= D - 1 and k11 + k01 <= D - 1

    # Re-build with access to pool by wrapping encode_base? Wait: encode_base uses its own VarPool
    # and does not return the pool, so we allocate new aux vars starting at enc.num_vars + 1!
    enc = encode_base(
        n=n, r0=r0, D=D, T=T,
        include_hmin_nbhd=include_hmin_nbhd,
        include_sb1=True,
        include_sb2=True,
    )
    pool = VarPool()
    pool._next = enc.num_vars + 1

    def E(u: int, v: int) -> int:
        return enc.e(u, v)

    def C(u: int, v: int) -> int:
        return enc.c(u, v)

    extra_clauses: List[List[int]] = []

    # 1. Profile units
    prof_cls: List[List[int]] = []
    for i in range(k11):
        prof_cls.append([E(0, 2 + i)])
        prof_cls.append([E(1, 2 + i)])
    for i in range(k10):
        prof_cls.append([E(0, 2 + k11 + i)])
        prof_cls.append([-E(1, 2 + k11 + i)])
    for i in range(k01):
        prof_cls.append([-E(0, 2 + k11 + k10 + i)])
        prof_cls.append([E(1, 2 + k11 + k10 + i)])
    extra_clauses.extend(prof_cls)
    enc.clause_counts["profile_units"] = len(prof_cls)

    # 2. Minimum degree via backward Totalizer: deg(v) >= max(1, r0 - D)
    d_min = max(1, r0 - D)
    mindeg_cls: List[List[int]] = []
    if not include_hmin_nbhd and d_min > 1:
        for v in range(n):
            inc_e = [
                E(u, v)
                for u in range(n)
                if u != v and not _is_forbidden_edge(u, v, r0)
            ]
            if d_min > len(inc_e):
                mindeg_cls.append([])
            else:
                outs, tcls = build_totalizer(pool, inc_e, cap=d_min, mode="backward")
                mindeg_cls.extend(tcls)
                mindeg_cls.append([outs[d_min - 1]])
    extra_clauses.extend(mindeg_cls)
    enc.clause_counts["min_degree_totalizer"] = len(mindeg_cls)

    # 3. r0 = 2D: b1Zero triangle-free clauses on clique edges
    b1z_cls: List[List[int]] = []
    if r10_b1zero:
        assert r0 == 2 * D
        for (u, v), cv in enc.clique_var.items():
            for w in range(n):
                if w == u or w == v:
                    continue
                if _is_forbidden_edge(u, w, r0) or _is_forbidden_edge(v, w, r0):
                    continue
                b1z_cls.append([-cv, -E(u, w), -E(v, w)])
    extra_clauses.extend(b1z_cls)
    enc.clause_counts["b1_zero"] = len(b1z_cls)

    enc.clauses.extend(extra_clauses)
    enc.num_vars = pool.num_vars
    enc.options["profile_split"] = True
    enc.options["r10_b1zero"] = r10_b1zero
    return enc


def unsplit_anchor_c6_tuples(
    n: int, r0: int, use_t2a: bool = True
) -> List[Tuple[int, int, int, int, int, int]]:
    tuples = list(anchor_edge_c6_tuples(n, r0))
    if not use_t2a:
        return tuples
    S = list(range(2, r0))
    O = list(range(r0, n))
    for z in (0, 1):
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                a, b = S[i], S[j]
                for o1 in O:
                    for o2 in O:
                        if o2 == o1:
                            continue
                        for o3 in O:
                            if o3 == o1 or o3 == o2:
                                continue
                            tuples.append((z, a, o1, o2, o3, b))
    return tuples


def profile_anchor_c6_tuples(
    n: int, r0: int, k11: int, k10: int, k01: int, use_t2a: bool = True
) -> List[Tuple[int, int, int, int, int, int]]:
    S11 = list(range(2, 2 + k11))
    S10 = list(range(2 + k11, 2 + k11 + k10))
    S01 = list(range(2 + k11 + k10, r0))
    N0 = S11 + S10
    N1 = S11 + S01
    S = list(range(2, r0))
    O = list(range(r0, n))
    SO = list(range(2, n))
    tuples: List[Tuple[int, int, int, int, int, int]] = []
    # Type 1
    for a0 in N0:
        for a1 in N1:
            if a0 == a1:
                continue
            for u in SO:
                if u == a0 or u == a1:
                    continue
                for v in SO:
                    if v == a0 or v == a1 or v == u:
                        continue
                    tuples.append((0, a0, u, v, a1, 1))
    # Type 2a
    if use_t2a:
        for z, Nz in ((0, N0), (1, N1)):
            for i in range(len(Nz)):
                for j in range(i + 1, len(Nz)):
                    a, b = Nz[i], Nz[j]
                    for o1 in O:
                        for o2 in O:
                            if o2 == o1:
                                continue
                            for o3 in O:
                                if o3 == o1 or o3 == o2:
                                    continue
                                tuples.append((z, a, o1, o2, o3, b))
    # Type 2b
    for z, Nz in ((0, N0), (1, N1)):
        for i in range(len(Nz)):
            for j in range(i + 1, len(Nz)):
                a, b = Nz[i], Nz[j]
                rem = [s for s in S if s != a and s != b]
                for s1 in rem:
                    for s2 in rem:
                        if s2 == s1:
                            continue
                        for s3 in rem:
                            if s3 == s1 or s3 == s2:
                                continue
                            tuples.append((z, a, s1, s2, s3, b))
    return tuples
