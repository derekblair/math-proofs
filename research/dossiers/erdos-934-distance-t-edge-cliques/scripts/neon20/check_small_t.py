import sys
sys.path.insert(0, '/var/tmp/e934neon20/snap')
from mpmath import mp, mpf, log10
import cond2t3_budget as CB
import lat2t_budget as LB

mp.dps = 50
print("=== Checking t=3..9 at dp=0.5, K0=1e6, Kpsi=1 ===")
for t in [3, 4, 5, 6, 8]:
    lo, hi = mpf(-(0.4*t + 30)), mpf(-3)
    r = CB.best(t, mpf(10)**lo, mpf('0.5'), mpf(10)**6, dps=40, mode='Hmass', Kpsi=mpf(1))
    if r is None or r[0] >= 0:
        print(f"t={t}: NO CONTRADICTION even at 10^{float(lo)}")
        continue
    for _ in range(20):
        m = (lo + hi)/2
        rm = CB.best(t, mpf(10)**m, mpf('0.5'), mpf(10)**6, dps=40, mode='Hmass', Kpsi=mpf(1))
        if rm is not None and rm[0] < 0: lo = m
        else: hi = m
    xq = mp.floor(lo*100)/100
    r = CB.best(t, mpf(10)**xq, mpf('0.5'), mpf(10)**6, dps=40, mode='Hmass', Kpsi=mpf(1))
    mp.dps = 60
    tot, side, o = CB.cond(t, mpf(10)**xq, *r[1], mpf('0.5'), mpf(10)**6, out=True, Kpsi=mpf(1))
    mp.dps = 50
    print(f"t={t}: eps0~10^{float(lo):.2f} xq={float(xq):.2f} tot={float(tot):.3e} side={all(side.values())} params={[float(p) for p in r[1]]}")
