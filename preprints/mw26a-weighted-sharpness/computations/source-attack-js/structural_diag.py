#!/usr/bin/env python3
"""
Quick structural diagnostics on Jacobi-Stirling polynomials:
1) Are p_{k,i}(n) (as polynomials in n) real-rooted?
2) Check the u-variable polynomials B_{k,i}(u) and their coefficients / interlacing / total positivity.
3) Check the exact matrix of coefficients of B_{k,i}(u) and A_{k,i}(t) for PF / TP2 / interlacing.
4) Check if a bivariate polynomial in (u, z) with a DIFFERENT power of u or (1+u) is real stable!
   Wait: earlier we checked sum (1-t)^i A_{k,i}(t) z^i and sum A_{k,i}(t) z^i.
   WHAT ABOUT sum B_{k,i}(u) z^i?!
   Check B_k(u, z) = sum_{i=0}^k B_{k,i}(u) z^i = prod_{j=1}^k T_j(T_j + z) ...
   Wait: earlier B_k(u, z) WAS P_k(t, z) (up to (1+u)^...):
   Let's check B_k(u, z) = (1+u)^{2k-1} sum_{i=0}^k A_{k,i}(u/(1+u)) (z/(1+u))^i = (1+u)^{2k-1} P_k(t, z)!
   Aha, so P_k(t, z) failed stability at z = 10.
   WHAT ABOUT sum_{i=0}^k B_{k,i}(u) (u * z)^i or (1+u)^i z^i or (-z)^i?!
   Let's check ALL candidate bivariate polynomials for real stability!
"""

from sturm_jacobi_stirling import (
    generate_A_operator,
    generate_A_from_JS,
    poly_add_z,
    poly_deg_z,
    sturm_test_integer_prs,
)
from fractions import Fraction


def poly_mul_z(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def apply_Tk(k, f):
    """T_k(f)(u) = (1 + (k+1)u) f(u) + u(1+u) f'(u)."""
    d = len(f) - 1
    out = [0] * (d + 2)
    for r in range(d + 2):
        # coeff of u^r in (1+(k+1)u)f + (u+u^2)f':
        # from 1*f: f[r]
        # from (k+1)u*f: (k+1)*f[r-1]
        # from u*f': r*f[r]
        # from u^2*f': (r-1)*f[r-1]
        c_r = f[r] if r <= d else 0
        c_prev = f[r - 1] if r - 1 >= 0 else 0
        out[r] = (r + 1) * c_r + (k + r) * c_prev
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def generate_B(k_max):
    B = {(1, 0): [1, 2], (1, 1): [1]}
    for k in range(2, k_max + 1):
        for i in range(k + 1):
            t1 = apply_Tk(k, B[(k - 1, i)]) if i <= k - 1 else [0]
            t2 = B[(k - 1, i - 1)] if i - 1 >= 0 else [0]
            B[(k, i)] = apply_Tk(k, poly_add_z(t1, t2))
    return B


def check_JS_poly_roots():
    print("=== 1. Are p_{k,i}(n) (polynomials in n) real-rooted? ===")
    # Compute p_{k,i}(n) via Newton interpolation from JS(n+k, n; z)
    K = 5
    max_n = 3 * K + 2
    max_m = max_n + K
    JS = {(0, 0): [1]}
    for m in range(1, max_m + 1):
        for n in range(1, min(m, max_n) + 1):
            p1 = JS.get((m - 1, n - 1), [0])
            p2 = JS.get((m - 1, n), [0])
            deg = max(len(p1) - 1, len(p2))
            cur = [0] * (deg + 1)
            for idx, c in enumerate(p1):
                cur[idx] += c
            for idx, c in enumerate(p2):
                cur[idx] += n * n * c
                cur[idx + 1] += n * c
            while len(cur) > 1 and cur[-1] == 0:
                cur.pop()
            JS[(m, n)] = cur

    for k in range(1, 5):
        for i in range(k + 1):
            deg = 3 * k - i
            vals = []
            for n in range(deg + 1):
                pz = JS.get((n + k, n), [0])
                vals.append(Fraction(pz[i] if i < len(pz) else 0))
            # Lagrange / Newton interpolation to get exact polynomial in n
            # Forward differences -> falling factorial -> monomial
            diffs = [vals[0]]
            cur = list(vals)
            for step in range(1, deg + 1):
                cur = [cur[j + 1] - cur[j] for j in range(len(cur) - 1)]
                diffs.append(cur[0])
            # poly(n) = sum_{r=0}^deg diffs[r] / r! * n*(n-1)*...*(n-r+1)
            poly_q = [Fraction(0)] * (deg + 1)
            ff = [Fraction(1)]
            fact = 1
            for r in range(deg + 1):
                if r > 0:
                    fact *= r
                    # multiply ff by (n - (r-1))
                    nxt = [Fraction(0)] * (len(ff) + 1)
                    for idx, c in enumerate(ff):
                        nxt[idx] -= c * (r - 1)
                        nxt[idx + 1] += c
                    ff = nxt
                coeff = diffs[r] / fact
                for idx, c in enumerate(ff):
                    poly_q[idx] += coeff * c
            # Clear denominators
            import math
            den = 1
            for c in poly_q:
                den = math.lcm(den, c.denominator)
            poly_z = [int(c * den) for c in poly_q]
            r = sturm_test_integer_prs(poly_z)
            if not r["is_real_rooted"] or k <= 2:
                print(f"  p_{{{k},{i}}}(n) (deg {deg}): real_roots={r['real_roots']}, is_rr={r['is_real_rooted']}")


def check_bivariate_candidates():
    print("\n=== 2. Check candidate bivariate polynomials in (u, z) for real stability ===")
    B = generate_B(5)
    # Candidate forms:
    # (a) sum B_{k,i}(u) * (u^a * (1+u)^b * z)^i  for a,b in {-1,0,1,2}
    # Remember B_{k,i}(u) has deg 2k-i-1.
    # For fixed real z, we want sum B_{k,i}(u) * f(u)^i * z^i to be real-rooted for ALL real z (pos AND neg)!
    candidates = [
        ("B_{k,i}(u) z^i", lambda u_i: [1]),
        ("B_{k,i}(u) (u z)^i", lambda u_i: [0] * u_i + [1]),
        ("B_{k,i}(u) ((1+u) z)^i", None),
        ("B_{k,i}(u) (u(1+u) z)^i", None),
        ("B_{k,i}(u) ((1+2u) z)^i", None),
    ]
    def poly_pow(p, e):
        r = [1]
        for _ in range(e):
            r = poly_mul_z(r, p)
        return r

    factors = [
        ("1", [1]),
        ("u", [0, 1]),
        ("1+u", [1, 1]),
        ("1+2u", [1, 2]),
        ("u(1+u)", [0, 1, 1]),
        ("-u", [0, -1]),
    ]
    for fname, fpoly in factors:
        ok_all_k = True
        first_fail = None
        for k in range(2, 6):
            for z0 in [-10, -3, -2, -1, 1, 2, 3, 10]:
                tot = [0]
                for i in range(k + 1):
                    term = poly_mul_z(B[(k, i)], poly_pow(fpoly, i))
                    zi = z0 ** i
                    term = [c * zi for c in term]
                    tot = poly_add_z(tot, term)
                r = sturm_test_integer_prs(tot)
                if not r["is_real_rooted"]:
                    ok_all_k = False
                    first_fail = (k, z0, r["real_roots"], r["sqfree_deg"])
                    break
            if not ok_all_k:
                break
        print(f"  sum B_{{k,i}}(u) * ({fname} * z)^i: all real z tested real-rooted? {ok_all_k} (first fail: {first_fail})")


def check_pos_z_Bk():
    print("\n=== 3. Wait: what about sum B_{k,i}(u) * (z)^i or A_{k,i}(t) * z^i for z > 0 ONLY? ===")
    B = generate_B(8)
    for fname, fpoly in [("1", [1]), ("u", [0, 1]), ("1+u", [1, 1]), ("1+2u", [1, 2])]:
        def poly_pow(p, e):
            r = [1]
            for _ in range(e):
                r = poly_mul_z(r, p)
            return r
        ok = True
        first_fail = None
        for k in range(2, 9):
            for z0 in [1, 2, 5, 10, 100]:
                tot = [0]
                for i in range(k + 1):
                    term = poly_mul_z(B[(k, i)], poly_pow(fpoly, i))
                    zi = z0 ** i
                    term = [c * zi for c in term]
                    tot = poly_add_z(tot, term)
                r = sturm_test_integer_prs(tot)
                if not r["is_real_rooted"]:
                    ok = False
                    first_fail = (k, z0, r["real_roots"], r["sqfree_deg"])
                    break
            if not ok:
                break
        print(f"  z>0 only, sum B_{{k,i}}(u) * ({fname}*z)^i: all real-rooted (k<=8)? {ok} (first fail: {first_fail})")


if __name__ == "__main__":
    check_JS_poly_roots()
    check_bivariate_candidates()
    check_pos_z_Bk()
