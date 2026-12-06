# uniform check of c_t = 10^-(a t + b) for 4 <= t <= T, TGEN_L2 budget (candidate)
import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import tgl2_budget as B
from mpmath import mpf
a=mpf(sys.argv[1]); b=mpf(sys.argv[2]); T=int(sys.argv[3]); step=int(sys.argv[4]) if len(sys.argv)>4 else 1
worst=None
for t in range(4,T+1,step):
    e=mpf(10)**(-(a*t+b)); r=B.best(t,e)
    nv=None if r is None else r[0]*mpf(4)**t/54
    print(t, 'FAIL' if r is None or r[0]>=0 else f'{float(r[0]):.3e} norm {float(nv):.3f}', flush=True)
    if r is None or r[0]>=0: worst=('FAIL',t); break
    if worst is None or nv>worst[0]: worst=(nv,t)
print('worst normalised',worst)
