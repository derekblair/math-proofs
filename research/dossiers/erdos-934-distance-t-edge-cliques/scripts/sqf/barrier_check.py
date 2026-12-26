# Exact checks for notes/BARRIER_4T.md (candidate). Formal moments S_j (GEN_T §2 / T_GEN): S_j = 36*4^-j (j<=t), S_{t+k} = 36*4^-t (2-(-1/2)^k) (k>=1).
from fractions import Fraction as F
import itertools, random
def S(t, j): return 36*F(1,4)**j if j <= t else 36*F(1,4)**t*(2-F(-1,2)**(j-t))
n = 0
for t in range(2, 41):
    for j in range(0, 4*t+5):
        mu = 36*F(1,4)**j + F(81,2)*F(1,4)**t
        assert abs(S(t,j) - mu) <= F(81,2)*F(1,4)**t; n += 1                    # dual measure bound (Prop. part 1)
        if j >= t-1:
            assert S(t,j) == 72*F(1,4)**t + (-1)**(t+1)*36*F(1,2)**t*F(-1,2)**j; n += 1   # two-atom identity (part 2)
    assert S(t,t) - S(t,t+1) == -54*F(1,4)**t; n += 1                             # u^t(1-u)
    # sharpness of 81/2 up to factor: sup over k of e_k = 2-(-1/2)^k-4^-k is 9/4 at k=1
    ek = [2-F(-1,2)**k-F(1,4)**k for k in range(1, 60)]; assert max(ek) == F(9,4) and min(ek) == F(27,16); n += 2
# random nonnegative tests h = p^2 (+ (1-u^2) r^2) of degree <= 3t, check -V <= 81/2 4^-t ||c||_1
rng = random.Random(1)
def polmul(a, b):
    r = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for k, y in enumerate(b): r[i+k] += x*y
    return r
for trial in range(3000):
    t = rng.randint(2, 12); dp = rng.randint(0, (3*t)//2)
    p = [F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(dp+1)]; h = polmul(p, p)
    if rng.random() < 0.5:
        r_ = [F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(dp)] or [F(1)]
        h2 = polmul([F(1), F(0), F(-1)], polmul(r_, r_)); L = max(len(h), len(h2)); h = [(h[i] if i < len(h) else 0) + (h2[i] if i < len(h2) else 0) for i in range(L)]
    V = sum(c*S(t, j) for j, c in enumerate(h)); l1 = sum(abs(c) for c in h)
    if l1: assert -V <= F(81,2)*F(1,4)**t*l1; n += 1
print('barrier_check: exact checks', n, 'violations 0')
