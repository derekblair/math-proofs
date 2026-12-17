# [VER934-8] t=3 instance of my (VER934-7) SQRT_FREE budget: L2 test (1-u^2)(u-1/4)^2, 7 rho-bar in ErrG (RHOE=7),
# D = empty at t=3 (the (t-3) factor makes dbar = 0), theta switchable. mpmath 330 digits (inherited).
import v_sqf_budget as B
from mpmath import mpf, log10
def test3(t):
    assert t == 3
    return {0: mpf(1)/16, 1: mpf(-1)/2, 2: mpf(15)/16, 3: mpf(1)/2, 4: mpf(-1)}
B.test = test3
def setth(th): B.TH = mpf(th)
def run(eps, th='0.2', **kw):
    setth(th); kw.setdefault('RHOE', 7)
    return B.best(3, mpf(eps), kgrid=range(20, 400), **kw)
def thresh(th='0.2', lo=-14, hi=-7, **kw):
    setth(th); kw.setdefault('RHOE', 7)
    return B.thresh(3, lo=lo, hi=hi, kgrid=range(20, 400), **kw)
