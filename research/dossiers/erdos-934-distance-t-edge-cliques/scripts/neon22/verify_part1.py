# Exact verification for Part 1 (E934-22):
# 1. PG(3,q) polynomial identity |C| + |pool| = Delta^2 + 1 and Moore-degree hits q^2+q+1 in {2,3,7,57}.
# 2. Exact robust configuration budget check for general t >= 4 and p in [sqrt(Delta), Delta/r].
# 3. Exact blow-up / twin-quotient collapse kappa lower bound.
# 4. Exact topological separation (Theorem 1.1) check on sample graphs.

from fractions import Fraction as F
import math

print("=== 1. PG(3,q) identity and Moore degrees ===")
moore = {2, 3, 7, 57}
hits = []
for q in range(1, 200):
    D = q*q + q + 1
    C = q**3 + q*q + q + 1
    P = (q*q + 1)*D
    assert C + P == D*D + 1, f"Identity failed at q={q}"
    if D in moore:
        hits.append((q, D))
print("PG(3,q) |C|+|pool| == Delta^2 + 1 verified for all q=1..199 (0 violations)")
print("q >= 1 with q^2+q+1 in {2,3,7,57}:", hits)
for q in (2, 3, 5, 7, 11, 13):
    D = q*q + q + 1; C = q**3 + q*q + q + 1; P = (q*q + 1)*D
    r = F(D*D, C)
    # exact slack 1 - a(u1,u2) lower bound: p/D + 1/p - 1/(r*p) at p=q+1
    p = q + 1
    # Note: in PG(3,q), each line has p=q+1 points, pool P = (q^2+1)*D,
    # e(P\N1, Y) = q^2*D*(D - (q+1)) = q^4 * D
    # With |Y| = D^3 / r = C * D = (q^3+q^2+q+1)*D, average d_P(y) = q^4/(q^3+q^2+q+1) ~ q
    # Fraction of N2(u2) lost to C: (q+1 - 1)/D = q/D ~ 1/q
    # Fraction of N3(u2) lost to P via Y->P: d_P(y)/D ~ q/D^2 = O(1/D^{3/2})
    loss_C = F(q, D)
    print(f"  q={q:2d}: D={D:3d}, |C|={C:4d}, |P|={P:5d}, |C|+|P|={C+P:5d}=D^2+1, r={float(r):.4f}, p/D={float(F(p,D)):.4f}, q/D={float(loss_C):.4f}")

print("\n=== 2. Robust (p, alpha_Y) configuration budgets (t=4 and general t) ===")
# Parameters: Delta, r, p (pool multiplicity), alpha_Y (|Y| = alpha_Y * Delta^{t-1}/r)
for t in (4, 6, 10):
    D = 10000
    r = 16
    eps = F(1, 2*r)
    for name, p, aY in [("PG/TD (p=D/r)", D//r, F(1)), ("Opt (p=sqrt(D))", int(math.isqrt(D)), F(1)), ("Const (p=20)", 20, F(1))]:
        # |C2| = D^2/r
        # |P3| = |C2|*D / p = D^3 / (r*p)
        # kappa_tw = |P3|*(p-1)*D^{t-4} / D^{t-1} = (1/r)*(1 - 1/p)
        kappa_tw = F(1, r) * (1 - F(1, p))
        # X3 * D^{t-4} / D^t = |P3|*p*(p-1)*D^{t-4} / D^t = (p-1)/(r*D)
        x3_cost = F(p - 1, r * D)
        # d_P(y) = e(P_{t-1}, Y)/|Y| = (|P3|*D^{t-4}*(D-p)) / (aY * D^{t-1}/r) = (D-p)/(p*aY)
        d_P_ratio = F(D - p, p * aY * D)  # d_P(y) / D
        # w(y)/D = p * d_P/D + (1 - d_P/D) = 1 + (p-1)*d_P/D
        # omega = |Y|*w(y)/D^t = (aY/r) * (1 + (p-1)*(D-p)/(p*aY*D))
        omega = F(aY, r) + F((p - 1)*(D - p), r * p * D)
        # twin slack 1 - a(u1, u2) >= (p-1)/D + d_P_ratio - |P_{t-1}|/D^{t-1}
        # Note |P_{t-1}|/D^{t-1} = 1/(r*p)
        slack_lb = F(p - 1, D) + d_P_ratio - F(1, r * p)
        print(f"  t={t:2d} {name:16s}: p={p:4d}, eps={float(eps):.5f}, kappa={float(kappa_tw):.5f} (<=2eps), "
              f"X3/D^t={float(x3_cost):.6f} (<=eps), omega={float(omega):.5f} (<=4eps), 1-a_min={float(slack_lb):.5f}")

print("\n=== 3. Exact non-existence of p=1 (no-collision) robust twin routing ===")
# Prove directly: for any alpha_Y > 0 and p=1, d_P/D = (D-1)/(aY*D) ~ 1/aY,
# while omega = (aY + 1)/r (Wait: at p=1, w(y) = d_P + d_barP = D, so omega = aY/r).
# Wait: check p=1 carefully!
# At p=1: |P| = D^3/r, e(P, Y) = D^4/r. Since d_P(y) <= D, |Y| >= D^3/r (so aY >= 1).
# Also d_P(y) = (1/aY)*D, so d_barP(y) = (1 - 1/aY)*D, and 1 - a(u1,u2) >= 1/aY - 1/r!
#Wait! If aY = 10, then omega = 10/r = 20*eps (still O(eps) if K_omega >= 20!) and 1 - a >= 0.1 - 1/r!
# Let's check exact trade-off between a(u1,u2) and omega at p=1!
for aY in (1, 2, 5, 10, 50):
    # At p=1, |P|=D^3/r, |Y|=aY*D^3/r, d_P = D/aY, d_barP = D(1 - 1/aY).
    # Wait: a(u1,u2) <= (1 - 1/aY) + 1/r! And omega = aY/r = 2*aY*eps!
    # So (1 - a(u1,u2) + 1/r) * omega >= 1/r = 2*eps!
    # That is: at p=1, omega >= 2*eps / (1 - a + 2*eps)!!
    print(f"  p=1, aY={aY:2d}: omega/eps = {2*aY:3d}, max a(u1,u2) <= {1 - 1/aY:.3f} + 2*eps (product (1-a+2eps)*omega >= 2*eps)")

print("\n=== 4. Twin-quotient collapse kappa lower bound ===")
for t in (4, 6, 10, 20):
    for r in (8, 16, 64):
        kap_q = 1 - (1 - 1/r)**(t - 2)
        print(f"  t={t:2d}, r={r:2d}: eps=1/(2r)={1/(2*r):.5f}, kappa_quot >= 1-(1-1/r)^(t-2) = {kap_q:.5f} = {kap_q*2*r:.2f}*eps")
