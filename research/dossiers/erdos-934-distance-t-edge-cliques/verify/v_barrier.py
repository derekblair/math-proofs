# [VER934-7] independent exact check of BARRIER_4T Proposition (1),(2) + LP probe of sharpness
from fractions import Fraction as F
import sys
def S(t, j): return 36*F(1,4)**j if j <= t else 36*F(1,4)**t*(2 - F(-1,2)**(j-t))
n = 0
for t in range(1, 61):
    for j in range(0, 6*t + 10):
        d = S(t, j) - (36*F(1,4)**j + F(81,2)*F(1,4)**t)
        assert -F(81,2)*F(1,4)**t <= d <= F(81,2)*F(1,4)**t; n += 1
        if j <= t: assert d == -F(81,2)*F(1,4)**t; n += 1
        else:
            k = j - t; ek = 2 - F(-1,2)**k - F(1,4)**k
            assert d == F(1,4)**t*(36*ek - F(81,2)) and F(27,16) <= ek <= F(9,4); n += 2
        if j >= t - 1:
            assert S(t, j) == 72*F(1,4)**t + (-1)**(t+1)*36*F(1,2)**t*F(-1,2)**j; n += 1
    # u^t(1-u): V = -54 4^-t, ||c||_1 = 2 -> ratio 27 4^-t
    assert S(t, t) - S(t, t+1) == -54*F(1,4)**t; n += 1
print("exact identities:", n, "checks, 0 violations")
# LP probe: sup of -V(h)/||c||_1 over h>=0 on a fine grid of [-1,1] (grid relaxation => upper estimate of the true sup)
try:
    import numpy as np
    from scipy.optimize import linprog
    for t in (2, 3, 4, 5, 6):
        for D in (t+1, t+3, 2*t+2, 3*t):
            Sj = np.array([float(S(t, j)*4**t) for j in range(D+1)])
            xs = np.linspace(-1, 1, 1601); Vm = np.vander(xs, D+1, increasing=True)
            # variables c = p - q, p,q >= 0; min Sj.(p-q) s.t. sum(p+q) <= 1, Vm(p-q) >= 0
            c = np.concatenate([Sj, -Sj]); A = np.vstack([np.hstack([-Vm, Vm]), np.ones((1, 2*(D+1)))]); b = np.concatenate([np.zeros(len(xs)), [1]])
            r = linprog(c, A_ub=A, b_ub=b, bounds=(0, None), method='highs')
            print(f"t={t} D={D}: sup -V*4^t/||c||_1 (grid LP) = {-r.fun:.4f}   (bound 40.5, u^t(1-u) gives 27)", flush=True)
except Exception as e:
    print("LP probe skipped:", e)
