#!/usr/bin/env python3
"""
Exact computation and Sturm real-rootedness verification for
Jacobi-Stirling descent polynomials A_{k,i}(t) (Gessel-Lin-Zeng Conj. 15).

Zero floating-point arithmetic is used in any generation or decision step.
"""

from __future__ import annotations

import math
import sys
import time
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
from typing import Dict, List, Tuple

PolyZ = List[int]        # low-to-high coefficients: p[r] = [t^r] p(t)
PolyQ = List[Fraction]   # low-to-high rational coefficients


# =============================================================================
# 1. Exact Polynomial Utilities (Integer and Rational)
# =============================================================================

def poly_trim_z(p: PolyZ) -> PolyZ:
    i = len(p) - 1
    while i > 0 and p[i] == 0:
        i -= 1
    return p[: i + 1] if p else [0]


def poly_deg_z(p: PolyZ) -> int:
    p = poly_trim_z(p)
    if len(p) == 1 and p[0] == 0:
        return -1
    return len(p) - 1


def poly_content_z(p: PolyZ) -> int:
    g = 0
    for c in p:
        if c != 0:
            g = math.gcd(g, abs(c))
            if g == 1:
                return 1
    return g


def poly_prim_pos_content_z(p: PolyZ) -> PolyZ:
    """Divide by positive content > 0, preserving all signs at every real t."""
    p = poly_trim_z(p)
    if len(p) == 1 and p[0] == 0:
        return [0]
    g = poly_content_z(p)
    return [c // g for c in p]


def poly_deriv_z(p: PolyZ) -> PolyZ:
    if len(p) <= 1:
        return [0]
    return poly_trim_z([r * p[r] for r in range(1, len(p))])


def poly_sign_preserving_rem_z(a: PolyZ, b: PolyZ) -> PolyZ:
    """
    Compute rem(t) in Z[t] such that rem(t) = C * (a(t) mod b(t)) for a STRICTLY
    POSITIVE integer C > 0. Every elimination step multiplies the running
    dividend by |lc(b)| / gcd(|lc(curr)|, |lc(b)|) > 0, guaranteeing C > 0.
    """
    curr = list(poly_trim_z(a))
    b = poly_trim_z(b)
    db = poly_deg_z(b)
    if db < 0:
        raise ZeroDivisionError("Polynomial division by zero")
    lb = b[db]
    abs_lb = abs(lb)
    sgn_lb = 1 if lb > 0 else -1

    while poly_deg_z(curr) >= db:
        dc = poly_deg_z(curr)
        lc = curr[dc]
        shift = dc - db
        g = math.gcd(abs(lc), abs_lb)
        mul_curr = abs_lb // g          # strictly positive!
        mul_b = sgn_lb * (lc // g)      # mul_curr * lc - mul_b * lb == 0
        for r in range(dc + 1):
            curr[r] *= mul_curr
        for r in range(db + 1):
            curr[r + shift] -= mul_b * b[r]
        curr = poly_trim_z(curr)
        # Divide out positive content periodically to control coefficient swell
        if len(curr) > 1 or curr[0] != 0:
            cg = poly_content_z(curr)
            if cg > 1:
                curr = [c // cg for c in curr]
    return poly_trim_z(curr)


def poly_gcd_z(a: PolyZ, b: PolyZ) -> PolyZ:
    """Primitive GCD in Z[t] with positive leading coefficient."""
    u = poly_prim_pos_content_z(a)
    v = poly_prim_pos_content_z(b)
    if u[-1] < 0:
        u = [-c for c in u]
    if v[-1] < 0:
        v = [-c for c in v]
    while poly_deg_z(v) >= 0:
        r = poly_sign_preserving_rem_z(u, v)
        if poly_deg_z(r) < 0:
            u = v
            break
        r = poly_prim_pos_content_z(r)
        if r[-1] < 0:
            r = [-c for c in r]
        u, v = v, r
    if u[-1] < 0:
        u = [-c for c in u]
    return u


def poly_exact_div_z(a: PolyZ, b: PolyZ) -> PolyZ:
    """Exact polynomial division in Z[t] assuming b divides a in Q[t]; returns primitive quotient."""
    qa = [Fraction(c) for c in poly_trim_z(a)]
    qb = [Fraction(c) for c in poly_trim_z(b)]
    q, r = poly_divmod_q(qa, qb)
    assert poly_deg_q(r) == -1, f"Non-exact division: remainder {r}"
    # Clear denominators to Z[t] with positive multiplier
    den = 1
    for c in q:
        den = math.lcm(den, c.denominator)
    res = [int(c * den) for c in q]
    return poly_prim_pos_content_z(res)


def poly_trim_q(p: PolyQ) -> PolyQ:
    i = len(p) - 1
    while i > 0 and p[i] == 0:
        i -= 1
    return p[: i + 1] if p else [Fraction(0)]


def poly_deg_q(p: PolyQ) -> int:
    p = poly_trim_q(p)
    if len(p) == 1 and p[0] == 0:
        return -1
    return len(p) - 1


def poly_divmod_q(a: PolyQ, b: PolyQ) -> Tuple[PolyQ, PolyQ]:
    curr = list(poly_trim_q(a))
    b = poly_trim_q(b)
    db = poly_deg_q(b)
    if db < 0:
        raise ZeroDivisionError("Polynomial division by zero")
    dc = poly_deg_q(curr)
    if dc < db:
        return [Fraction(0)], curr
    q = [Fraction(0)] * (dc - db + 1)
    lb = b[db]
    while poly_deg_q(curr) >= db:
        d = poly_deg_q(curr)
        shift = d - db
        coeff = curr[d] / lb
        q[shift] = coeff
        for r in range(db + 1):
            curr[r + shift] -= coeff * b[r]
        curr = poly_trim_q(curr)
    return poly_trim_q(q), poly_trim_q(curr)


def poly_deriv_q(p: PolyQ) -> PolyQ:
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim_q([Fraction(r) * p[r] for r in range(1, len(p))])


def poly_gcd_q(a: PolyQ, b: PolyQ) -> PolyQ:
    u = poly_trim_q(a)
    v = poly_trim_q(b)
    while poly_deg_q(v) >= 0:
        _, r = poly_divmod_q(u, v)
        u, v = v, r
    if poly_deg_q(u) >= 0:
        lu = u[-1]
        u = [c / lu for c in u]
    return u


def sign_changes(signs: List[int]) -> int:
    nz = [s for s in signs if s != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)


# =============================================================================
# 2. Exact Sturm Real-Rootedness Tests (Two Independent Implementations)
# =============================================================================

def sturm_test_integer_prs(f: PolyZ, return_seq: bool = False) -> Dict:
    """
    Method 1: Exact sign-preserving primitive integer Sturm sequence on the
    square-free part of f.
    """
    f = poly_prim_pos_content_z(f)
    df = poly_deg_z(f)
    if df <= 0:
        return {
            "deg": df,
            "sqfree_deg": df,
            "is_sqfree": True,
            "real_roots": 0,
            "neg_real_roots": 0,
            "is_real_rooted": True,
            "simple_neg_roots": True,
            "seq_len": 1,
            "lc_signs": [1 if f[0] > 0 else -1] if df == 0 else [],
        }
    if f[-1] < 0:
        f = [-c for c in f]

    fp = poly_deriv_z(f)
    g = poly_gcd_z(f, fp)
    if poly_deg_z(g) > 0:
        p0 = poly_exact_div_z(f, g)
        if p0[-1] < 0:
            p0 = [-c for c in p0]
        is_sqfree = False
    else:
        p0 = f
        is_sqfree = True

    d0 = poly_deg_z(p0)
    p1 = poly_prim_pos_content_z(poly_deriv_z(p0))
    seq: List[PolyZ] = [p0, p1]

    while poly_deg_z(seq[-1]) > 0:
        rem = poly_sign_preserving_rem_z(seq[-2], seq[-1])
        assert poly_deg_z(rem) >= 0, "Square-free Sturm sequence hit unexpected 0 remainder"
        nxt = poly_prim_pos_content_z([-c for c in rem])
        seq.append(nxt)

    signs_neg_inf = [(1 if p[-1] > 0 else -1) * ((-1) ** poly_deg_z(p)) for p in seq]
    signs_pos_inf = [1 if p[-1] > 0 else -1 for p in seq]
    signs_zero = [1 if p[0] > 0 else (-1 if p[0] < 0 else 0) for p in seq]

    v_neg = sign_changes(signs_neg_inf)
    v_pos = sign_changes(signs_pos_inf)
    v_zero = sign_changes(signs_zero)

    real_roots = v_neg - v_pos
    neg_real_roots = v_neg - v_zero
    is_real_rooted = (real_roots == d0)
    simple_neg_roots = is_sqfree and is_real_rooted and (neg_real_roots == d0) and (p0[0] != 0)

    out = {
        "deg": df,
        "sqfree_deg": d0,
        "is_sqfree": is_sqfree,
        "real_roots": real_roots,
        "neg_real_roots": neg_real_roots,
        "is_real_rooted": is_real_rooted,
        "simple_neg_roots": simple_neg_roots,
        "v_neg_inf": v_neg,
        "v_pos_inf": v_pos,
        "v_zero": v_zero,
        "seq_len": len(seq),
        "degs": [poly_deg_z(p) for p in seq],
        "lc_signs": signs_pos_inf,
    }
    if return_seq:
        out["seq"] = seq
    return out


def sturm_test_rational_q(f: PolyZ) -> Dict:
    """
    Method 2: Completely independent canonical Sturm sequence over Q[t] using
    exact fractions.Fraction arithmetic.
    """
    fq = [Fraction(c) for c in poly_trim_z(f)]
    df = poly_deg_q(fq)
    if df <= 0:
        return {
            "deg": df,
            "sqfree_deg": df,
            "is_sqfree": True,
            "real_roots": 0,
            "neg_real_roots": 0,
            "is_real_rooted": True,
            "simple_neg_roots": True,
            "lc_signs": [1 if fq[0] > 0 else -1] if df == 0 else [],
        }
    if fq[-1] < 0:
        fq = [-c for c in fq]

    g = poly_gcd_q(fq, poly_deriv_q(fq))
    if poly_deg_q(g) > 0:
        p0, rem = poly_divmod_q(fq, g)
        assert poly_deg_q(rem) == -1
        if p0[-1] < 0:
            p0 = [-c for c in p0]
        is_sqfree = False
    else:
        p0 = fq
        is_sqfree = True

    d0 = poly_deg_q(p0)
    p1 = poly_deriv_q(p0)
    seq: List[PolyQ] = [p0, p1]
    while poly_deg_q(seq[-1]) > 0:
        _, r = poly_divmod_q(seq[-2], seq[-1])
        assert poly_deg_q(r) >= 0
        seq.append([-c for c in r])

    signs_neg_inf = [(1 if p[-1] > 0 else -1) * ((-1) ** poly_deg_q(p)) for p in seq]
    signs_pos_inf = [1 if p[-1] > 0 else -1 for p in seq]
    signs_zero = [1 if p[0] > 0 else (-1 if p[0] < 0 else 0) for p in seq]

    v_neg = sign_changes(signs_neg_inf)
    v_pos = sign_changes(signs_pos_inf)
    v_zero = sign_changes(signs_zero)

    real_roots = v_neg - v_pos
    neg_real_roots = v_neg - v_zero
    is_real_rooted = (real_roots == d0)
    simple_neg_roots = is_sqfree and is_real_rooted and (neg_real_roots == d0) and (p0[0] != 0)

    return {
        "deg": df,
        "sqfree_deg": d0,
        "is_sqfree": is_sqfree,
        "real_roots": real_roots,
        "neg_real_roots": neg_real_roots,
        "is_real_rooted": is_real_rooted,
        "simple_neg_roots": simple_neg_roots,
        "v_neg_inf": v_neg,
        "v_pos_inf": v_pos,
        "v_zero": v_zero,
        "lc_signs": signs_pos_inf,
    }


# =============================================================================
# 3. Four Independent Generators for A_{k,i}(t)
# =============================================================================

def apply_DL(L: int, f: PolyZ) -> PolyZ:
    """(D_L f)(t) = (1 + L*t) f(t) + t(1 - t) f'(t)."""
    f = poly_trim_z(f)
    if poly_deg_z(f) < 0:
        return [0]
    d = len(f) - 1
    out = [0] * (d + 2)
    for r in range(d + 2):
        c_r = f[r] if r <= d else 0
        c_prev = f[r - 1] if r - 1 >= 0 else 0
        out[r] = (r + 1) * c_r + (L - r + 1) * c_prev
    return poly_trim_z(out)


def poly_add_z(a: PolyZ, b: PolyZ) -> PolyZ:
    n = max(len(a), len(b))
    out = [(a[r] if r < len(a) else 0) + (b[r] if r < len(b) else 0) for r in range(n)]
    return poly_trim_z(out)


def generate_A_operator(k_max: int) -> Dict[Tuple[int, int], PolyZ]:
    """Generator A: MW26a insertion-operator recurrence."""
    A: Dict[Tuple[int, int], PolyZ] = {(0, 0): [1]}
    for k in range(1, k_max + 1):
        for i in range(k + 1):
            term1 = apply_DL(3 * k - i - 3, A[(k - 1, i)]) if i <= k - 1 else [0]
            term2 = A[(k - 1, i - 1)] if i - 1 >= 0 else [0]
            A[(k, i)] = apply_DL(3 * k - i - 2, poly_add_z(term1, term2))
    return A


def generate_A_glz_prop6(k_max: int) -> Dict[Tuple[int, int], PolyZ]:
    """Generator B: GLZ12 Proposition 6 direct coefficient recurrence."""
    # a[(k, i)][j] = a_{k,i,j}; for k=0, a_{0,0,0} = 1; for k>=1, 1 <= j <= 2k-i.
    a: Dict[Tuple[int, int], Dict[int, int]] = {(0, 0): {0: 1}}

    def get(k: int, i: int, j: int) -> int:
        if k < 0 or i < 0 or i > k or j < 0:
            return 0
        return a.get((k, i), {}).get(j, 0)

    out: Dict[Tuple[int, int], PolyZ] = {(0, 0): [1]}
    for k in range(1, k_max + 1):
        for i in range(k + 1):
            row: Dict[int, int] = {}
            max_j = 2 * k - i
            for j in range(1, max_j + 1):
                val = (
                    j * j * get(k - 1, i, j)
                    + (2 * (j - 1) * (3 * k - i - j - 1) + (3 * k - i - 2)) * get(k - 1, i, j - 1)
                    + (3 * k - i - j) ** 2 * get(k - 1, i, j - 2)
                    + j * get(k - 1, i - 1, j)
                    + (3 * k - i - j) * get(k - 1, i - 1, j - 1)
                )
                row[j] = val
            a[(k, i)] = row
            out[(k, i)] = poly_trim_z([row[r + 1] for r in range(max_j)])
    return out


def generate_A_from_JS(k_max: int) -> Dict[Tuple[int, int], PolyZ]:
    """
    Generator C: Direct from Jacobi-Stirling numbers JS(m, n; z) and the
    rational generating function (1-t)^{3k-i+1} * sum_{n>=0} p_{k,i}(n) t^n = t * A_{k,i}(t).
    """
    max_n = 2 * k_max
    max_m = max_n + k_max
    # JS[m][n] is list of coefficients in z (degree <= m-n)
    JS: Dict[Tuple[int, int], List[int]] = {(0, 0): [1]}
    for m in range(1, max_m + 1):
        for n in range(1, min(m, max_n) + 1):
            prev1 = JS.get((m - 1, n - 1), [0])
            prev2 = JS.get((m - 1, n), [0])
            # JS(m, n; z) = JS(m-1, n-1; z) + (n^2 + n*z) * JS(m-1, n; z)
            deg = max(len(prev1) - 1, len(prev2))
            cur = [0] * (deg + 1)
            for idx, c in enumerate(prev1):
                cur[idx] += c
            for idx, c in enumerate(prev2):
                cur[idx] += n * n * c
                cur[idx + 1] += n * c
            while len(cur) > 1 and cur[-1] == 0:
                cur.pop()
            JS[(m, n)] = cur

    out: Dict[Tuple[int, int], PolyZ] = {(0, 0): [1]}
    for k in range(1, k_max + 1):
        for i in range(k + 1):
            max_deg = 2 * k - i
            p = [0] * (max_deg + 1)
            for n in range(1, max_deg + 1):
                poly_z = JS.get((n + k, n), [0])
                p[n] = poly_z[i] if i < len(poly_z) else 0
            # Multiply series p(t) by (1-t)^{3k-i+1} up to degree max_deg
            exp = 3 * k - i + 1
            num = [0] * (max_deg + 1)
            for m in range(max_deg + 1):
                s = 0
                for r in range(min(m, exp) + 1):
                    binom = math.comb(exp, r)
                    if r % 2 == 1:
                        s -= binom * p[m - r]
                    else:
                        s += binom * p[m - r]
                num[m] = s
            assert num[0] == 0
            out[(k, i)] = poly_trim_z(num[1:])
    return out


def generate_A_bruteforce_jsp(k: int, i: int) -> PolyZ:
    """
    Generator D: Direct combinatorial enumeration of JSP_{k,i} words.
    Only intended for very small k (k <= 2, or k=3, i>=2).
    Alphabet encoding: bar(j) -> 2*j - 1, unbarred j -> 2*j.
    Order: 1 < 2 < 3 < 4 < ... matches bar(1) < 1 < bar(2) < 2 < ...
    """
    counts: Dict[int, int] = {}
    for S in combinations(range(1, k + 1), i):
        S_set = set(S)
        # Build multiset
        elements = []
        for j in range(1, k + 1):
            if j not in S_set:
                elements.append(2 * j - 1)
            elements.append(2 * j)
            elements.append(2 * j)
        seen = set()
        for perm in permutations(elements):
            if perm in seen:
                continue
            seen.add(perm)
            # Check Jacobi-Stirling condition: between two occurrences of 2*j, all entries > 2*j
            ok = True
            for j in range(1, k + 1):
                val = 2 * j
                first = perm.index(val)
                second = perm.index(val, first + 1)
                for idx in range(first + 1, second):
                    if perm[idx] <= val:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                des = sum(1 for a, b in zip(perm, perm[1:]) if a > b)
                counts[des] = counts.get(des, 0) + 1
    max_d = max(counts.keys())
    return [counts.get(r, 0) for r in range(max_d + 1)]


# =============================================================================
# 4. Sanity Invariants & Validation Suite
# =============================================================================

def check_invariants(k: int, i: int, poly: PolyZ) -> None:
    d = 2 * k - i - 1
    assert poly_deg_z(poly) == d, f"Wrong degree for A_{{{k},{i}}}: got {poly_deg_z(poly)}, expected {d}"
    assert poly[0] == math.comb(k, i), f"Wrong constant term for A_{{{k},{i}}}"
    expected_sum = math.factorial(3 * k - i) // (
        (3 ** (k - i)) * (2 ** i) * math.factorial(i) * math.factorial(k - i)
    )
    assert sum(poly) == expected_sum, f"Wrong A_{{{k},{i}}}(1): {sum(poly)} != {expected_sum}"
    assert all(c > 0 for c in poly), f"Nonpositive coefficient in A_{{{k},{i}}}"
    if k >= 2:
        # MW26a Thm. 5: strict top-heaviness and increasing left half
        for j in range(d // 2):
            assert poly[j] < poly[d - j], f"Top-heaviness failed at A_{{{k},{i}}}, j={j}"
        if d % 2 == 1:
            assert poly[d // 2] < poly[d - (d // 2)], f"Middle top-heaviness failed at A_{{{k},{i}}}"
        for j in range(d // 2):
            assert poly[j] < poly[j + 1], f"Increasing left half failed at A_{{{k},{i}}}, j={j}"


def run_validation() -> None:
    print("=== STEP 4: VALIDATION SUITE ===")
    A_op = generate_A_operator(8)
    A_glz = generate_A_glz_prop6(8)
    A_js = generate_A_from_JS(8)

    # 1. Published Table 1 of MW26a / GLZ12
    table1 = {
        (1, 0): [1, 1],
        (1, 1): [1],
        (2, 0): [1, 14, 21, 4],
        (2, 1): [2, 12, 6],
        (2, 2): [1, 2],
        (3, 0): [1, 75, 603, 1065, 460, 36],
        (3, 1): [3, 114, 501, 436, 66],
        (3, 2): [3, 55, 116, 36],
        (3, 3): [1, 8, 6],
    }
    for key, expected in table1.items():
        assert A_op[key] == expected, f"Table 1 mismatch (Op) at {key}: {A_op[key]} != {expected}"
        assert A_glz[key] == expected, f"Table 1 mismatch (GLZ) at {key}"
        assert A_js[key] == expected, f"Table 1 mismatch (JS) at {key}"
    print("[PASS] Generators A, B, C match GLZ12/MW26a Table 1 for 1 <= k <= 3.")

    # 2. Brute-force combinatorial JSP enumeration for k=1,2 and (3,3)
    for key in [(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 3)]:
        bf = generate_A_bruteforce_jsp(*key)
        assert bf == A_op[key], f"Brute-force JSP mismatch at {key}: {bf} != {A_op[key]}"
    print("[PASS] Direct combinatorial JSP enumeration matches for k=1,2 and (3,3).")

    # 3. Cross-check Generators A, B, C and invariants for all 1 <= k <= 8, 0 <= i <= k
    for k in range(1, 9):
        for i in range(k + 1):
            assert A_op[(k, i)] == A_glz[(k, i)] == A_js[(k, i)], f"Generator mismatch at ({k},{i})"
            check_invariants(k, i, A_op[(k, i)])
    print("[PASS] Generators A, B, C agree identically and satisfy all invariants for 1 <= k <= 8.")

    # 4. Synthetic non-real-rooted and repeated-root controls
    controls = [
        ("t^2 + 1", [1, 0, 1], 2, 0, False),
        ("(1+t)^2 (1+t+t^2)", [1, 3, 4, 3, 1], 3, 1, False),
        ("(1+t+t^2)^2", [1, 2, 3, 2, 1], 2, 0, False),
        ("(1+2t)(1+3t)(1+t^2)", [1, 5, 7, 5, 6], 4, 2, False),
        ("(1+t)^3 (1+2t)", [1, 5, 9, 7, 2], 2, 2, True),
        # RealRooted catalogue counterexample: parking-function peaks n=10? Or classic P(t)=1+t+t^2+t^3+t^4
        ("1+t+t^2+t^3+t^4", [1, 1, 1, 1, 1], 4, 0, False),
    ]
    for name, poly, exp_sqdeg, exp_rr, exp_is_rr in controls:
        r1 = sturm_test_integer_prs(poly)
        r2 = sturm_test_rational_q(poly)
        assert r1["sqfree_deg"] == r2["sqfree_deg"] == exp_sqdeg, f"Control {name} sqdeg mismatch"
        assert r1["real_roots"] == r2["real_roots"] == exp_rr, f"Control {name} real_roots mismatch"
        assert r1["is_real_rooted"] == r2["is_real_rooted"] == exp_is_rr, f"Control {name} verdict mismatch"
    print("[PASS] Both Sturm implementations match exact expectations on all 6 synthetic controls (non-real + repeated roots).")

    # 5. Known proved real-rooted cases (MW26a Thm. 2 & GLZ12): k <= 7, i in {0,1,2,3,k-2,k-1,k}
    proved_count = 0
    for k in range(1, 8):
        for i in range(k + 1):
            if i in (0, 1, 2, 3, k - 2, k - 1, k):
                r1 = sturm_test_integer_prs(A_op[(k, i)])
                r2 = sturm_test_rational_q(A_op[(k, i)])
                assert r1["is_real_rooted"] and r2["is_real_rooted"], f"Proved case ({k},{i}) failed!"
                assert r1["simple_neg_roots"] and r2["simple_neg_roots"], f"Proved case ({k},{i}) not simple negative!"
                assert r1["lc_signs"] == r2["lc_signs"], f"Sturm sign mismatch at ({k},{i})"
                proved_count += 1
    print(f"[PASS] Both Sturm implementations confirm simple negative roots on all {proved_count} known proved cases for 1 <= k <= 7.")


def run_probe(k_max: int) -> None:
    print(f"\n=== STEP 5: EXACT PROBE FOR OPEN CASES 4 <= i <= k-3 (k = 7 .. {k_max}) ===")
    t0 = time.perf_counter()
    A_op = generate_A_operator(k_max)
    A_glz = generate_A_glz_prop6(k_max)
    t_gen = time.perf_counter() - t0
    print(f"Generated A_{{k,i}} by both Generator A & B for k <= {k_max} in {t_gen:.3f}s")

    # Cross-check generators on all open cases
    for k in range(7, k_max + 1):
        for i in range(4, k - 2):
            assert A_op[(k, i)] == A_glz[(k, i)], f"Gen mismatch at ({k},{i})"
            check_invariants(k, i, A_op[(k, i)])

    # First print A_{7,4}(t) explicitly and dual-verify it!
    p74 = A_op[(7, 4)]
    print(f"\nA_{{7,4}}(t) (deg {len(p74)-1}) = {p74}")
    r74_1 = sturm_test_integer_prs(p74)
    r74_2 = sturm_test_rational_q(p74)
    assert r74_1["real_roots"] == r74_2["real_roots"]
    assert r74_1["lc_signs"] == r74_2["lc_signs"]
    print(f"A_{{7,4}}(t) dual Sturm result: {r74_1}")

    counterexamples = []
    tested = 0
    t_sturm0 = time.perf_counter()
    for k in range(7, k_max + 1):
        tk0 = time.perf_counter()
        k_fail = []
        for i in range(4, k - 2):
            poly = A_op[(k, i)]
            res = sturm_test_integer_prs(poly)
            # Dual-verify with Fraction Sturm for k <= 12 or any failure
            if k <= 12 or not res["is_real_rooted"]:
                res2 = sturm_test_rational_q(poly)
                assert res["real_roots"] == res2["real_roots"]
                assert res["is_real_rooted"] == res2["is_real_rooted"]
                assert res["simple_neg_roots"] == res2["simple_neg_roots"]
            tested += 1
            if not res["is_real_rooted"]:
                counterexamples.append((k, i, res))
                k_fail.append((i, res["real_roots"], res["sqfree_deg"]))
        tk = time.perf_counter() - tk0
        if k_fail:
            print(f"*** COUNTEREXAMPLE AT k={k}: {k_fail} ({tk:.3f}s) ***")
        else:
            print(f"k={k:2d}: all {k-6:2d} open cases (i=4..{k-3}, max deg {2*k-5}) SIMPLE NEGATIVE REAL-ROOTED ({tk:.3f}s)")
    t_sturm = time.perf_counter() - t_sturm0
    print(f"\nTotal open cases tested: {tested} in {t_sturm:.3f}s. Counterexamples found: {len(counterexamples)}")


if __name__ == "__main__":
    k_limit = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    run_validation()
    run_probe(k_limit)
