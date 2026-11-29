#!/usr/bin/env python3
"""
Independent Python Lean-spec serializer for CNFC6_D5.lean / l149/CNF.lean.
Used to verify 100% SHA-256 byte-identity against Lean-emitted DIMACS CNFs,
and as the exact formula generator for Phase 0/1 CEGAR and Phase 2 certification.
"""

from dataclasses import dataclass
from typing import Iterable, List, Optional, Sequence, Tuple


def e_var(n: int, u: int, v: int) -> int:
    return (u * n + v + 1) if u < v else (v * n + u + 1)


def c_var(n: int, u: int, v: int) -> int:
    return n * n + e_var(n, u, v)


def base_top(n: int) -> int:
    return 2 * n * n + 1


def cpairs(n: int, r0: int) -> List[Tuple[int, int]]:
    return [(u, v) for u in range(r0) for v in range(u + 1, n)]


def ordered_pairs(xs: Sequence) -> List[Tuple]:
    res = []
    m = len(xs)
    for i in range(m):
        for j in range(i + 1, m):
            res.append((xs[i], xs[j]))
    return res


def core_clauses(n: int, r0: int) -> List[List[int]]:
    cp = cpairs(n, r0)
    cl: List[List[int]] = [[e_var(n, 0, 1)], [c_var(n, 0, 1)]]
    for s in range(r0 - 2):
        cl.append([e_var(n, 0, 2 + s), e_var(n, 1, 2 + s)])
    for o in range(n - r0):
        cl.append([-e_var(n, 0, r0 + o)])
        cl.append([-e_var(n, 1, r0 + o)])
    for u, v in cp:
        cl.append([-c_var(n, u, v), e_var(n, u, v)])
    for o in range(n - r0):
        cl.append([c_var(n, 2 + s, r0 + o) for s in range(r0 - 2)])
    for s in range(r0 - 2):
        cl.append([c_var(n, 2 + s, w) for w in range(n) if w != 2 + s])
    for (a, b), (x, y) in ordered_pairs(cp):
        if a != x and a != y and b != x and b != y:
            cl.append([
                -c_var(n, a, b), -c_var(n, x, y),
                e_var(n, a, x), e_var(n, a, y), e_var(n, b, x), e_var(n, b, y),
            ])
    for s in range(max(0, r0 - 3)):
        cl.append([e_var(n, 0, 2 + s), -e_var(n, 0, 3 + s)])
        cl.append([
            -e_var(n, 0, 2 + s), -e_var(n, 0, 3 + s),
            e_var(n, 1, 2 + s), -e_var(n, 1, 3 + s),
        ])
    return cl


def at_most_seq(lits: Sequence[int], k: int, base: int) -> Tuple[List[List[int]], int]:
    m = len(lits)
    if m <= k:
        return [], base
    if k == 0:
        return [[-l] for l in lits], base

    def s(i: int, j: int) -> int:
        return base + i * k + j

    cl: List[List[int]] = []
    for i, l in enumerate(lits):
        if i + 1 < m:
            cl.append([-l, s(i, 0)])
        if 0 < i and i + 1 < m:
            for j in range(k):
                cl.append([-s(i - 1, j), s(i, j)])
            for j in range(k - 1):
                cl.append([-l, -s(i - 1, j), s(i, j + 1)])
        if 0 < i:
            cl.append([-l, -s(i - 1, k - 1)])
    return cl, base + (m - 1) * k


def at_least_seq(lits: Sequence[int], k: int, base: int) -> Tuple[List[List[int]], int]:
    m = len(lits)
    if k == 0:
        return [], base
    if m < k:
        return [[]], base

    def s(i: int, j: int) -> int:
        return base + i * k + j

    cl: List[List[int]] = []
    for i, l in enumerate(lits):
        if i == 0:
            cl.append([-s(0, 0), l])
            for j in range(k - 1):
                cl.append([-s(0, j + 1)])
        else:
            cl.append([-s(i, 0), s(i - 1, 0), l])
            for j in range(k - 1):
                cl.append([-s(i, j + 1), s(i - 1, j)])
                cl.append([-s(i, j + 1), s(i - 1, j + 1), l])
    cl.append([s(m - 1, k - 1)])
    return cl, base + m * k


def lex_ge_enc(xs: Sequence[int], ys: Sequence[int], base: int) -> Tuple[List[List[int]], int]:
    m = len(xs)
    if m == 0:
        return [], base

    def q(k: int) -> int:
        return base + k

    cl: List[List[int]] = []
    for k, (x, y) in enumerate(zip(xs, ys)):
        if k == 0:
            cl.append([x, -y])
        else:
            cl.append([-q(k - 1), x, -y])
        if k + 1 < m:
            if k == 0:
                cl.append([q(0), -x, -y])
                cl.append([q(0), x, y])
            else:
                cl.append([q(k), -q(k - 1), -x, -y])
                cl.append([q(k), -q(k - 1), x, y])
    return cl, base + (m - 1)


def deg_lits(n: int, r0: int, u: int) -> List[int]:
    return [
        e_var(n, u, v)
        for v in range(n)
        if v != u and not ((u < 2 and r0 <= v) or (v < 2 and r0 <= u))
    ]


def cnf_gen(n: int, r0: int, D: int, T: int) -> Tuple[List[List[int]], int]:
    cl = core_clauses(n, r0)
    top = base_top(n)
    for u in range(n):
        c, top = at_most_seq(deg_lits(n, r0, u), D, top)
        cl.extend(c)
    c, top = at_least_seq([c_var(n, u, v) for u, v in cpairs(n, r0)], T, top)
    cl.extend(c)
    for o in range(max(0, n - r0 - 1)):
        xs = [e_var(n, 2 + s, r0 + o) for s in range(max(0, r0 - 2))]
        ys = [e_var(n, 2 + s, r0 + o + 1) for s in range(max(0, r0 - 2))]
        c, top = lex_ge_enc(xs, ys, top)
        cl.extend(c)
    return cl, top


def profile_unit_clauses_d5(n: int, k11: int, k10: int, k01: int) -> List[List[int]]:
    cl: List[List[int]] = []
    for i in range(k11):
        cl.append([e_var(n, 0, 2 + i)])
        cl.append([e_var(n, 1, 2 + i)])
    for i in range(k10):
        cl.append([e_var(n, 0, 2 + k11 + i)])
        cl.append([-e_var(n, 1, 2 + k11 + i)])
    for i in range(k01):
        cl.append([-e_var(n, 0, 2 + k11 + k10 + i)])
        cl.append([e_var(n, 1, 2 + k11 + k10 + i)])
    return cl


def common_nbrs_d5(n: int, r0: int, u: int, v: int) -> List[int]:
    return [
        w for w in range(n)
        if w != u and w != v and not ((u < 2 and r0 <= w) or (v < 2 and r0 <= w))
    ]


def b1_zero_clauses_d5(n: int, r0: int) -> List[List[int]]:
    cl: List[List[int]] = []
    for u, v in cpairs(n, r0):
        for w in common_nbrs_d5(n, r0, u, v):
            cl.append([-c_var(n, u, v), -e_var(n, u, w), -e_var(n, v, w)])
    return cl


def light_base_cnf(
    n: int, r0: int, D: int, T: int, k11: int, k10: int, k01: int
) -> Tuple[List[List[int]], int]:
    base_cl, top = cnf_gen(n, r0, D, T)
    d_min = max(1, r0 - D)
    min_deg_cl: List[List[int]] = []
    for u in range(n):
        c, top = at_least_seq(deg_lits(n, r0, u), d_min, top)
        min_deg_cl.extend(c)
    return base_cl + profile_unit_clauses_d5(n, k11, k10, k01) + min_deg_cl, top


def r10_light_base_cnf(n: int, D: int, T: int) -> Tuple[List[List[int]], int]:
    r0 = 2 * D
    cl, top = light_base_cnf(n, r0, D, T, 0, D - 1, D - 1)
    return cl + b1_zero_clauses_d5(n, r0), top


C6Tuple = Tuple[int, int, int, int, int, int]


def valid_c6_tuple(n: int, t: C6Tuple) -> bool:
    v0, v1, v2, v3, v4, v5 = t
    return (
        0 <= v0 < n and 0 <= v1 < n and 0 <= v2 < n and
        0 <= v3 < n and 0 <= v4 < n and 0 <= v5 < n and
        len({v0, v1, v2, v3, v4, v5}) == 6
    )


def unsplit_anchor_c6_tuples(n: int, r0: int, use_t2a: bool) -> List[C6Tuple]:
    s_verts = [2 + i for i in range(max(0, r0 - 2))]
    o_verts = [r0 + i for i in range(max(0, n - r0))]
    so_verts = [2 + i for i in range(max(0, n - 2))]
    t1: List[C6Tuple] = []
    for a in s_verts:
        for b in s_verts:
            if a == b:
                continue
            for u in so_verts:
                if u == a or u == b:
                    continue
                for v in so_verts:
                    if v == a or v == b or v == u:
                        continue
                    t1.append((0, a, u, v, b, 1))
    t2a: List[C6Tuple] = []
    if use_t2a:
        for z in (0, 1):
            for a, b in ordered_pairs(s_verts):
                for o1 in o_verts:
                    for o2 in o_verts:
                        if o2 == o1:
                            continue
                        for o3 in o_verts:
                            if o3 == o1 or o3 == o2:
                                continue
                            t2a.append((z, a, o1, o2, o3, b))
    return t1 + t2a


def prof_anchor_c6_tuples(
    n: int, r0: int, k11: int, k10: int, k01: int, use_t2a: bool
) -> List[C6Tuple]:
    s11 = [2 + i for i in range(k11)]
    s10 = [2 + k11 + i for i in range(k10)]
    s01 = [2 + k11 + k10 + i for i in range(k01)]
    n0 = s11 + s10
    n1 = s11 + s01
    s_verts = [2 + i for i in range(max(0, r0 - 2))]
    o_verts = [r0 + i for i in range(max(0, n - r0))]
    so_verts = [2 + i for i in range(max(0, n - 2))]
    t1: List[C6Tuple] = []
    for a0 in n0:
        for a1 in n1:
            if a0 == a1:
                continue
            for u in so_verts:
                if u == a0 or u == a1:
                    continue
                for v in so_verts:
                    if v == a0 or v == a1 or v == u:
                        continue
                    t1.append((0, a0, u, v, a1, 1))
    t2a: List[C6Tuple] = []
    if use_t2a:
        for z, nz in ((0, n0), (1, n1)):
            for a, b in ordered_pairs(nz):
                for o1 in o_verts:
                    for o2 in o_verts:
                        if o2 == o1:
                            continue
                        for o3 in o_verts:
                            if o3 == o1 or o3 == o2:
                                continue
                            t2a.append((z, a, o1, o2, o3, b))
    t2b: List[C6Tuple] = []
    for z, nz in ((0, n0), (1, n1)):
        for a, b in ordered_pairs(nz):
            rem = [s for s in s_verts if s != a and s != b]
            for s1 in rem:
                for s2 in rem:
                    if s2 == s1:
                        continue
                    for s3 in rem:
                        if s3 == s1 or s3 == s2:
                            continue
                        t2b.append((z, a, s1, s2, s3, b))
    return t1 + t2a + t2b


def c6_cut_clause(n: int, t: C6Tuple) -> List[int]:
    v0, v1, v2, v3, v4, v5 = t
    return [
        -e_var(n, v0, v1), -e_var(n, v1, v2), -e_var(n, v2, v3),
        -e_var(n, v3, v4), -e_var(n, v4, v5), -e_var(n, v5, v0),
    ]


@dataclass(frozen=True)
class LeafSpec:
    n: int
    r0: int
    kind: str  # "unsplit" | "light" | "r10Light"
    k11: int = 0
    k10: int = 0
    k01: int = 0
    use_t2a: bool = True
    extra_cuts: Tuple[C6Tuple, ...] = ()

    @property
    def leaf_id(self) -> str:
        if self.kind == "unsplit":
            t2 = "t2a" if self.use_t2a else "t1"
            return f"n{self.n}_r{self.r0}_unsplit_{t2}"
        if self.kind == "light":
            t2 = "t2a" if self.use_t2a else "not2a"
            return f"n{self.n}_r{self.r0}_p{self.k11}_{self.k10}_{self.k01}_{t2}"
        if self.kind == "r10Light":
            return f"n{self.n}_r{self.r0}_r10light"
        raise ValueError(self.kind)


def anchor_c6_tuples(spec: LeafSpec) -> List[C6Tuple]:
    if spec.kind == "unsplit":
        return unsplit_anchor_c6_tuples(spec.n, spec.r0, spec.use_t2a)
    if spec.kind == "light":
        return prof_anchor_c6_tuples(
            spec.n, spec.r0, spec.k11, spec.k10, spec.k01, spec.use_t2a
        )
    if spec.kind == "r10Light":
        return prof_anchor_c6_tuples(spec.n, spec.r0, 0, 4, 4, True)
    raise ValueError(spec.kind)


def cnf_d5_gen(spec: LeafSpec, D: int = 5, T: int = 16) -> Tuple[List[List[int]], int]:
    if spec.kind == "unsplit":
        base_cl, next_top = cnf_gen(spec.n, spec.r0, D, T)
    elif spec.kind == "light":
        base_cl, next_top = light_base_cnf(
            spec.n, spec.r0, D, T, spec.k11, spec.k10, spec.k01
        )
    elif spec.kind == "r10Light":
        base_cl, next_top = r10_light_base_cnf(spec.n, D, T)
    else:
        raise ValueError(spec.kind)
    all_cuts = [t for t in (anchor_c6_tuples(spec) + list(spec.extra_cuts)) if valid_c6_tuple(spec.n, t)]
    cls = base_cl + [c6_cut_clause(spec.n, t) for t in all_cuts]
    return cls, next_top - 1


def write_dimacs_stream(path: str, num_vars: int, clauses: Iterable[Sequence[int]], num_clauses: Optional[int] = None) -> None:
    cls_list = clauses if isinstance(clauses, list) else list(clauses)
    ncls = len(cls_list) if num_clauses is None else num_clauses
    with open(path, "w") as f:
        f.write(f"p cnf {num_vars} {ncls}\n")
        for c in cls_list:
            f.write(" ".join(str(x) for x in c) + " 0\n")


def audit_dimacs_file(path: str, expected_num_vars: int, expected_num_clauses: int) -> None:
    header_vars = None
    header_cls = None
    count = 0
    with open(path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p cnf "):
                parts = s.split()
                assert len(parts) == 4
                header_vars = int(parts[2])
                header_cls = int(parts[3])
                continue
            lits = [int(x) for x in s.split()]
            assert lits and lits[-1] == 0, f"Malformed clause line: {s}"
            body = lits[:-1]
            assert len(body) > 0, "Empty clause in DIMACS!"
            for lit in body:
                assert lit != 0 and abs(lit) <= expected_num_vars, f"Bad lit {lit} > {expected_num_vars}"
            count += 1
    assert header_vars == expected_num_vars, f"Header vars {header_vars} != {expected_num_vars}"
    assert header_cls == expected_num_clauses == count, f"Header clauses {header_cls} vs expected {expected_num_clauses} vs actual {count}"
