import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sqf_budget as B
from mpmath import mpf
a = mpf(sys.argv[1]); b = mpf(sys.argv[2]); T = int(sys.argv[3]); K3 = mpf(sys.argv[4]) if len(sys.argv) > 4 else mpf(44)
B.K3 = K3; worst = None
for t in range(4, T+1):
    r = B.best(t, mpf(10)**(-(a*t + b)))
    if r is None or r[0] >= 0: print(t, 'FAIL', flush=True); worst = ('FAIL', t); break
    nv = float(r[0]*mpf(4)**t/54); print(t, f'{float(r[0]):.3e} norm {nv:.3f}', flush=True)
    if worst is None or nv > worst[0]: worst = (nv, t)
print('worst normalised', worst, 'K3', float(K3))
