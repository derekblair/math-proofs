import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sqf_budget as B
from mpmath import mpf, floor
for t in [4,5,6,7,8,9,10,11,12,16,20,30,50,100]:
    l = B.threshold(t, lo=-400 if t > 30 else -200); c = int(floor(l)) - 1; b = B.best(t, mpf(10)**c)
    B.K3 = mpf(132); b3 = B.best(t, mpf(10)**c); B.K3 = mpf(44)
    print(f"t={t} eps0=10^{float(l):.3f} quote 1e{c}: total {float(b[0]):.4e} norm {float(b[0]*4**t/54):.3f} | K3x3 at quote: {float(b3[0]) if b3 else None}", flush=True)
