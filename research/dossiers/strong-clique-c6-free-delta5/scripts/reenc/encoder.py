#!/usr/bin/env python3
"""
Independent SAT encoder for the C6-free strong clique reduced-witness problem,
written directly from the Lean specification in:
  - STRC6/l149/Reduction.lean (ReducedWitness, reduced_defect_inequality, reduced_min_degree)
  - STRC6/l149/Reduction6.lean (ReducedWitness6)
  - STRC6/l149/Soundness.lean (SortedWitness: SB1 on S, SB2 on O)
  - STRC6/v2_B4/ReductionC6.lean & SoundnessC6.lean (subgraph C6Free)

Uses our own variable numbering, our own bidirectional/unidirectional Totalizer
tree cardinality encodings, our own suffix lex-ge encoding for SB2, and our own
meet-in-the-middle canonical 6-cycle finder for lazy CEGAR.
"""

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Set, Tuple


class VarPool:
    """Simple 1-based SAT variable allocator."""

    def __init__(self) -> None:
        self._next = 1
        self.names: Dict[int, str] = {}

    def new_var(self, name: str = "") -> int:
        v = self._next
        self._next += 1
        if name:
            self.names[v] = name
        return v

    @property
    def num_vars(self) -> int:
        return self._next - 1


def build_totalizer(
    pool: VarPool,
    lits: Sequence[int],
    cap: int,
    mode: str = "both",
) -> Tuple[List[int], List[List[int]]]:
    """
    Build a unary Totalizer tree over `lits`, capped at `cap`.
    Returns `(outs, clauses)` where `outs` has length `min(len(lits), cap)` and
    `outs[k - 1]` represents `(sum(lits) >= k)` for `1 <= k <= len(outs)`:
      - mode="forward":  sum(lits) >= k  ==>  outs[k - 1]
      - mode="backward": outs[k - 1]     ==>  sum(lits) >= k
      - mode="both":     outs[k - 1]     <=>  sum(lits) >= k
    """
    if mode not in ("forward", "backward", "both"):
        raise ValueError(f"Unknown totalizer mode: {mode}")
    m = len(lits)
    if m == 0 or cap <= 0:
        return [], []
    if m == 1:
        return [lits[0]], []

    mid = m // 2
    nA = mid
    nB = m - mid
    A, clauses_A = build_totalizer(pool, lits[:mid], cap, mode)
    B, clauses_B = build_totalizer(pool, lits[mid:], cap, mode)
    clauses = clauses_A + clauses_B

    out_len = min(m, cap)
    P = [pool.new_var() for _ in range(out_len)]
    lenA = len(A)
    lenB = len(B)

    if mode in ("forward", "both"):
        for a in range(0, lenA + 1):
            for b in range(0, lenB + 1):
                k = a + b
                if 1 <= k <= out_len:
                    cl: List[int] = []
                    if a > 0:
                        cl.append(-A[a - 1])
                    if b > 0:
                        cl.append(-B[b - 1])
                    cl.append(P[k - 1])
                    clauses.append(cl)

    if mode in ("backward", "both"):
        for a in range(0, lenA + 1):
            for b in range(0, lenB + 1):
                k = a + b + 1
                if 1 <= k <= out_len:
                    cl = []
                    if a < nA:
                        cl.append(A[a])
                    if b < nB:
                        cl.append(B[b])
                    cl.append(-P[k - 1])
                    clauses.append(cl)

    return P, clauses


def encode_lex_ge_suffix(
    pool: VarPool, xs: Sequence[int], ys: Sequence[int]
) -> List[List[int]]:
    """
    Suffix-based encoding of big-endian lexicographic order `xs >=_lex ys`.
    Uses fresh variables `ge[1..m-1]` with semantics `ge[i] ==> xs[i:] >=_lex ys[i:]`,
    fixing `ge[0] = True`. Sound and complete (existentially over `ge`).
    """
    assert len(xs) == len(ys)
    m = len(xs)
    if m == 0:
        return []
    if m == 1:
        return [[xs[0], -ys[0]]]

    clauses: List[List[int]] = []
    ge = [0] + [pool.new_var() for _ in range(1, m)]

    # i = 0 (ge[0] is fixed True)
    clauses.append([xs[0], -ys[0]])
    clauses.append([xs[0], ge[1]])
    clauses.append([-ys[0], ge[1]])

    # 1 <= i <= m - 2
    for i in range(1, m - 1):
        clauses.append([-ge[i], xs[i], -ys[i]])
        clauses.append([-ge[i], xs[i], ge[i + 1]])
        clauses.append([-ge[i], -ys[i], ge[i + 1]])

    # i = m - 1
    clauses.append([-ge[m - 1], xs[m - 1], -ys[m - 1]])
    return clauses


@dataclass
class EncodedInstance:
    n: int
    r0: int
    D: int
    T: int
    num_vars: int
    edge_var: Dict[Tuple[int, int], int]
    clique_var: Dict[Tuple[int, int], int]
    clauses: List[List[int]]
    clause_counts: Dict[str, int] = field(default_factory=dict)
    options: Dict[str, bool] = field(default_factory=dict)

    def e(self, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return self.edge_var[(u, v)]

    def c(self, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return self.clique_var[(u, v)]


def _is_forbidden_edge(u: int, v: int, r0: int) -> bool:
    """True iff {u, v} joins {0, 1} to O = [r0, n), forbidden by hR0_out."""
    if u > v:
        u, v = v, u
    return u < 2 and v >= r0


def encode_base(
    n: int,
    r0: int,
    D: int,
    T: int,
    include_hmin_nbhd: bool = True,
    include_sb1: bool = True,
    include_sb2: bool = True,
) -> EncodedInstance:
    """
    Encode the base SAT instance (before lazy C6 cuts) for a ReducedWitness /
    SortedWitness on Fin n with anchor neighborhood size r0, max degree D,
    and strong clique size >= T.
    """
    if not (2 <= r0 <= n and r0 <= 2 * D and T >= 1):
        raise ValueError(f"Invalid parameters: n={n}, r0={r0}, D={D}, T={T}")

    pool = VarPool()
    clauses: List[List[int]] = []
    counts: Dict[str, int] = {}

    def add_group(name: str, cls: List[List[int]]) -> None:
        clauses.extend(cls)
        counts[name] = counts.get(name, 0) + len(cls)

    # 1. Allocate candidate clique variables P_C first (our own numbering)
    clique_var: Dict[Tuple[int, int], int] = {}
    for u in range(r0):
        for v in range(u + 1, n):
            if not _is_forbidden_edge(u, v, r0):
                clique_var[(u, v)] = pool.new_var(f"c_{u}_{v}")

    # 2. Allocate graph edge variables for all unordered pairs 0 <= u < v < n
    edge_var: Dict[Tuple[int, int], int] = {}
    for v in range(1, n):
        for u in range(v):
            edge_var[(u, v)] = pool.new_var(f"e_{u}_{v}")

    def E(u: int, v: int) -> int:
        return edge_var[(u, v) if u < v else (v, u)]

    def C(u: int, v: int) -> int:
        return clique_var[(u, v) if u < v else (v, u)]

    # 3. Anchor edge: s(0, 1) in C' (hseed_mem)
    add_group("anchor", [[C(0, 1)], [E(0, 1)]])

    # 4. Clique edges are graph edges: C(u,v) -> E(u,v) (hclique.subset_edges)
    add_group(
        "clique_subset_edges",
        [[-cv, E(u, v)] for (u, v), cv in clique_var.items()],
    )

    # 5. Anchor neighborhood partition:
    #    hR0_in:  for s in [2, r0), E(0, s) v E(1, s)
    #    hR0_out: for o in [r0, n), -E(0, o) and -E(1, o)
    r0_in_cls = [[E(0, s), E(1, s)] for s in range(2, r0)]
    r0_out_cls: List[List[int]] = []
    for o in range(r0, n):
        r0_out_cls.append([-E(0, o)])
        r0_out_cls.append([-E(1, o)])
    add_group("r0_in", r0_in_cls)
    add_group("r0_out", r0_out_cls)

    # 6. Active vertices (hvertex_min & houtside_to_S):
    #    Every vertex v >= 2 must be incident to at least one edge in C'.
    #    (For o >= r0, the only incident pairs in clique_var are to s in S = [2, r0).)
    active_cls: List[List[int]] = []
    for v in range(2, n):
        inc_c = [
            C(u, v)
            for u in range(n)
            if u != v and ((u, v) if u < v else (v, u)) in clique_var
        ]
        active_cls.append(inc_c)
    add_group("vertex_active", active_cls)

    # 7. Pairwise strong adjacency on C' (hclique.pairwise_strong):
    #    For every disjoint pair of candidate clique edges {a,b}, {x,y}:
    #    C(a,b) & C(x,y) -> E(a,x) v E(a,y) v E(b,x) v E(b,y)
    #    (omitting any cross-edge fixed False by hR0_out).
    strong_cls: List[List[int]] = []
    cpairs = list(clique_var.keys())
    num_cpairs = len(cpairs)
    for i in range(num_cpairs):
        a, b = cpairs[i]
        ca = clique_var[(a, b)]
        for j in range(i + 1, num_cpairs):
            x, y = cpairs[j]
            if a == x or a == y or b == x or b == y:
                continue
            cl = [-ca, -clique_var[(x, y)]]
            for p in (a, b):
                for q in (x, y):
                    if not _is_forbidden_edge(p, q, r0):
                        cl.append(E(p, q))
            strong_cls.append(cl)
    add_group("strong_clique", strong_cls)

    # 8. Vertex degree bounds (hmaxDeg: deg(v) <= D; and if include_hmin_nbhd:
    #    reduced_min_degree: deg(v) >= r0 - D).
    #    When include_hmin_nbhd is True, we use bidirectional totalizer so
    #    deg_ge[v][k-1] <=> deg(v) >= k (for 1 <= k <= D).
    #    When False, forward-only suffices for deg(v) <= D.
    deg_mode = "both" if include_hmin_nbhd else "forward"
    min_deg = max(1, r0 - D) if include_hmin_nbhd else 1
    deg_ge: Dict[int, List[int]] = {}
    deg_cls: List[List[int]] = []
    for v in range(n):
        inc_e = [
            E(u, v)
            for u in range(n)
            if u != v and not _is_forbidden_edge(u, v, r0)
        ]
        outs, tcls = build_totalizer(pool, inc_e, cap=D + 1, mode=deg_mode)
        deg_cls.extend(tcls)
        # Upper bound: deg(v) <= D
        if len(outs) >= D + 1:
            deg_cls.append([-outs[D]])
        # Lower bound: deg(v) >= min_deg (always >= 1 by hvertex_min; >= r0 - D by reduced_min_degree)
        if min_deg > len(outs):
            deg_cls.append([])  # UNSAT
        elif include_hmin_nbhd:
            # Force deg(v) >= min_deg directly via bidirectional totalizer
            deg_cls.append([outs[min_deg - 1]])
        deg_ge[v] = outs
    add_group("degree_bounds", deg_cls)

    # 9. Minimum closed neighborhood property (hmin_nbhd -> reduced_defect_inequality):
    #    For every {u, v} in C':
    #      (D - deg(u)) + (D - deg(v)) + |N(u) cap N(v)| <= 2*D - r0.
    if include_hmin_nbhd:
        d_max = 2 * D - r0
        hmin_cls: List[List[int]] = []
        for (u, v), cv in clique_var.items():
            defect_lits: List[int] = []
            const_defect = 0
            for end in (u, v):
                outs = deg_ge[end]
                for k in range(min_deg + 1, D + 1):
                    if k <= len(outs):
                        defect_lits.append(-outs[k - 1])
                    else:
                        const_defect += 1
            for w in range(n):
                if w == u or w == v:
                    continue
                if _is_forbidden_edge(u, w, r0) or _is_forbidden_edge(v, w, r0):
                    continue
                cn = pool.new_var()
                hmin_cls.append([-E(u, w), -E(v, w), cn])
                defect_lits.append(cn)

            rem = d_max - const_defect
            if rem < 0:
                hmin_cls.append([-cv])
            elif len(defect_lits) > rem:
                t_outs, t_cls = build_totalizer(
                    pool, defect_lits, cap=rem + 1, mode="forward"
                )
                hmin_cls.extend(t_cls)
                hmin_cls.append([-cv, -t_outs[rem]])
        add_group("hmin_nbhd_defect", hmin_cls)

    # 10. Strong clique cardinality lower bound: |C'| >= T (hclique.card_ge)
    #     Backward-only totalizer capped at T with root output out[T-1] forced True.
    clique_lits = [clique_var[p] for p in cpairs]
    card_cls: List[List[int]] = []
    if T > len(clique_lits):
        card_cls.append([])  # UNSAT
    else:
        c_outs, c_tcls = build_totalizer(pool, clique_lits, cap=T, mode="backward")
        card_cls.extend(c_tcls)
        card_cls.append([c_outs[T - 1]])
    add_group("clique_size_ge_T", card_cls)

    # 11. Symmetry breaking fixed by Lean's SortedWitness (l149/Soundness.lean):
    #     SB1 on S = [2, r0):
    #       hSB1_0: E(0, s+1) -> E(0, s)
    #       hSB1_1: E(0, s) & E(0, s+1) & E(1, s+1) -> E(1, s)
    if include_sb1:
        sb1_cls: List[List[int]] = []
        for s in range(2, r0 - 1):
            sb1_cls.append([-E(0, s + 1), E(0, s)])
            sb1_cls.append([-E(0, s), -E(0, s + 1), -E(1, s + 1), E(1, s)])
        add_group("sb1_sort_S", sb1_cls)

    #     SB2 on O = [r0, n):
    #       hSB2: adj_S(o) >=_lex adj_S(o+1) for r0 <= o < n - 1
    if include_sb2:
        sb2_cls: List[List[int]] = []
        for o in range(r0, n - 1):
            xs = [E(s, o) for s in range(2, r0)]
            ys = [E(s, o + 1) for s in range(2, r0)]
            sb2_cls.extend(encode_lex_ge_suffix(pool, xs, ys))
        add_group("sb2_lex_O", sb2_cls)

    return EncodedInstance(
        n=n,
        r0=r0,
        D=D,
        T=T,
        num_vars=pool.num_vars,
        edge_var=edge_var,
        clique_var=clique_var,
        clauses=clauses,
        clause_counts=counts,
        options={
            "include_hmin_nbhd": include_hmin_nbhd,
            "include_sb1": include_sb1,
            "include_sb2": include_sb2,
        },
    )


def find_c6_cycles(
    n: int, edges: Set[Tuple[int, int]], limit: Optional[int] = None
) -> List[Tuple[int, int, int, int, int, int]]:
    """
    Meet-in-the-middle simple 6-cycle finder.
    Returns canonical 6-tuples (v0, v1, v2, v3, v4, v5) with v0 = min and v1 < v5.
    Every simple 6-cycle in `edges` is represented uniquely.
    """
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for lst in adj:
        lst.sort()

    cycles: List[Tuple[int, int, int, int, int, int]] = []
    for v0 in range(n - 5):
        # Collect all simple 3-edge paths (v0, v1, v2, v3) with v1, v2, v3 > v0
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
                            cyc = (v0, v1, v2, v3, v4, v5)
                        else:
                            cyc = (v0, v5, v4, v3, v2, v1)
                        cycles.append(cyc)
                        if limit is not None and len(cycles) >= limit:
                            return cycles
    return cycles


def anchor_edge_c6_tuples(n: int, r0: int) -> List[Tuple[int, int, int, int, int, int]]:
    """
    Enumerate all simple 6-cycles containing the anchor edge {0, 1} whose
    anchor-adjacent vertices lie in S = [2, r0) (forced by hR0_out):
        (0, a, u, v, b, 1)
    with a != b in S and u != v in [2, n) \\ {a, b}.
    Every tuple consists of 6 pairwise distinct vertices in 0..n-1, so its
    blocking clause is unconditionally sound under C6Free.
    """
    tuples: List[Tuple[int, int, int, int, int, int]] = []
    for a in range(2, r0):
        for b in range(2, r0):
            if b == a:
                continue
            for u in range(2, n):
                if u == a or u == b:
                    continue
                for v in range(2, n):
                    if v == a or v == b or v == u:
                        continue
                    tuples.append((0, a, u, v, b, 1))
    return tuples


def c6_cut_clause(
    enc: EncodedInstance, cyc: Tuple[int, int, int, int, int, int]
) -> List[int]:
    """Blocking clause forbidding the 6 edges of simple 6-cycle `cyc`."""
    assert len(cyc) == 6 and len(set(cyc)) == 6
    assert all(0 <= v < enc.n for v in cyc)
    return [-enc.e(cyc[i], cyc[(i + 1) % 6]) for i in range(6)]
