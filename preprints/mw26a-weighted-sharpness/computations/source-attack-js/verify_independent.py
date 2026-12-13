#!/usr/bin/env python3
"""
Independent pure-Python (stdlib-only, zero C++/GMP, zero float) verifier for:
  (A) Extended real-rootedness of A_{k,i}(t) (Gessel-Lin-Zeng Conj. 15) on open cases,
      cross-checking Generators A, B, C and both exact Sturm methods (integer PRS and Q[t] Fraction).
  (B) Exact non-real-rootedness witnesses refuting the weighted-sum generalization
      (Ma-Wang [MW26a, Cor. 2]) for i=4 (k=31), i=5 (k=16), i=6 (k=14), i=7 (k=13),
      and i=k-3 (k=28, i=25), via TWO independent generators of A_{k,S}(t):
        - Path 1: MW26a D_L insertion operators in t
        - Path 2: u-variable T_k operators on B_{k,S}(u) converted via A_{k,S}(t) = (1-t)^d B_{k,S}(t/(1-t))
"""

import time
from sturm_jacobi_stirling import (
    apply_DL,
    check_invariants,
    generate_A_from_JS,
    generate_A_glz_prop6,
    generate_A_operator,
    poly_deg_z,
    sturm_test_integer_prs,
    sturm_test_rational_q,
)
from structural_diag import apply_Tk


def compute_AkS_via_DL(k: int, S_set: set):
    p = [1]
    cur_len = 0
    for j in range(1, k + 1):
        if j in S_set:
            p = apply_DL(cur_len, p)
            cur_len += 2
        else:
            p = apply_DL(cur_len + 1, apply_DL(cur_len, p))
            cur_len += 3
    return p


def compute_AkS_via_Tk(k: int, S_set: set):
    """Independent path: compute B_{k,S}(u) via T_j, then map to A_{k,S}(t) = sum_r b_r t^r (1-t)^{d-r}."""
    b = [1]
    for j in range(1, k + 1):
        if j == 1:
            b = [1] if 1 in S_set else [1, 2]
        elif j in S_set:
            b = apply_Tk(j, b)
        else:
            b = apply_Tk(j, apply_Tk(j, b))
    d = len(b) - 1
    # Expand sum_{r=0}^d b[r] * t^r * (1-t)^{d-r}
    import math
    a = [0] * (d + 1)
    for r in range(d + 1):
        br = b[r]
        for s in range(d - r + 1):
            term = br * math.comb(d - r, s)
            if s % 2 == 1:
                a[r + s] -= term
            else:
                a[r + s] += term
    return a


def main():
    t0 = time.perf_counter()
    print("=== PART A: PURE-PYTHON INDEPENDENT VERIFICATION OF A_{k,i}(t) ===")
    A_op = generate_A_operator(30)
    A_glz = generate_A_glz_prop6(30)
    A_js = generate_A_from_JS(10)

    # 1. Exact agreement & dual Sturm (int PRS + Fraction Q[t]) for all open cases 7 <= k <= 12
    dual_checked = 0
    for k in range(7, 13):
        for i in range(4, k - 2):
            assert A_op[(k, i)] == A_glz[(k, i)]
            if k <= 10:
                assert A_op[(k, i)] == A_js[(k, i)]
            check_invariants(k, i, A_op[(k, i)])
            r1 = sturm_test_integer_prs(A_op[(k, i)])
            r2 = sturm_test_rational_q(A_op[(k, i)])
            assert r1["simple_neg_roots"] and r2["simple_neg_roots"]
            assert r1["real_roots"] == r2["real_roots"] == 2 * k - i - 1
            assert r1["lc_signs"] == r2["lc_signs"]
            dual_checked += 1
    print(f"[PASS] All {dual_checked} open cases for 7 <= k <= 12 verified by Gen A == Gen B (== Gen C for k<=10) AND dual Sturm (int PRS + Q[t] Fraction).")

    # 2. Pure-Python spot-checks on boundary open cases up to k = 30
    spots = [(15, 4), (15, 12), (20, 4), (20, 10), (20, 17), (25, 4), (25, 12), (25, 22), (30, 4), (30, 15), (30, 27)]
    for k, i in spots:
        assert A_op[(k, i)] == A_glz[(k, i)]
        check_invariants(k, i, A_op[(k, i)])
        r = sturm_test_integer_prs(A_op[(k, i)])
        assert r["simple_neg_roots"] and r["real_roots"] == 2 * k - i - 1
    print(f"[PASS] All {len(spots)} boundary/midpoint spot-checks up to k=30 (deg up to 55) verified in pure Python.")

    print("\n=== PART B: PURE-PYTHON INDEPENDENT VERIFICATION OF MW26a COROLLARY 2 OBSTRUCTION WITNESSES ===")
    witnesses = [
        ("smallest k (i=7)", 13, set(range(1, 8)), set(range(7, 14)), 1, 155, 18, 16, True),
        ("i=6",              14, set(range(1, 7)), set(range(9, 15)), 1, 370, 21, 19, True),
        ("i=5",              16, set(range(1, 6)), set(range(12, 17)), 1, 600, 26, 24, True),
        ("i=k-3 (3 ret.)",   28, set(range(1, 26)), set(range(4, 29)), 3, 800, 30, 28, False),
        ("i=4 (4 del.)",     31, {1, 2, 3, 4}, {28, 29, 30, 31}, 1, 924, 57, 55, False),
    ]
    for label, k, S1, S2, a, b, exp_deg, exp_rr, run_q in witnesses:
        t1 = time.perf_counter()
        p1_dl = compute_AkS_via_DL(k, S1)
        p2_dl = compute_AkS_via_DL(k, S2)
        p1_tk = compute_AkS_via_Tk(k, S1)
        p2_tk = compute_AkS_via_Tk(k, S2)
        assert p1_dl == p1_tk, f"Path 1 != Path 2 for {label} S1"
        assert p2_dl == p2_tk, f"Path 1 != Path 2 for {label} S2"
        assert poly_deg_z(p1_dl) == poly_deg_z(p2_dl) == exp_deg
        comb = [a * x + b * y for x, y in zip(p1_dl, p2_dl)]
        r1 = sturm_test_integer_prs(comb)
        assert r1["sqfree_deg"] == exp_deg, f"Unexpected sqfree_deg for {label}: {r1}"
        assert r1["real_roots"] == exp_rr, f"Unexpected real_roots for {label}: {r1}"
        assert not r1["is_real_rooted"]
        q_note = ""
        if run_q:
            r2 = sturm_test_rational_q(comb)
            assert r2["real_roots"] == exp_rr and r2["sqfree_deg"] == exp_deg and not r2["is_real_rooted"]
            assert r1["lc_signs"] == r2["lc_signs"]
            q_note = " + Q[t] Fraction Sturm MATCH"
        dt = time.perf_counter() - t1
        print(f"  [PASS] {label:16s} (k={k:2d}, |S|={len(S1):2d}): {a}*A_{{k,S_min}} + {b}*A_{{k,S_max}} -> "
              f"deg={exp_deg}, sqfree=True, real_roots={exp_rr} (non-real pair confirmed; DL==Tk{q_note}, {dt:.2f}s)")

    print(f"\nALL INDEPENDENT PURE-PYTHON VERIFICATIONS PASSED in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
