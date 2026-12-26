from v_t3sqf_budget import *
from mpmath import mpf
for th in ['0.2','0.25']:
    lo,hi=mpf(20),mpf(60)
    for _ in range(14):
        m=(lo+hi)/2; b=run(mpf('1e-9'),th,K3=m)
        if b and b[0]<0: lo=m
        else: hi=m
    print(f"breakeven K3 at 1e-9 th={th}: {float(lo):.2f}",flush=True)
for e in ['1.5e-9']:
    for th in ['0.2','0.25']:
        b=run(mpf(e),th,K3=mpf('20.01')); print(e,th,'K20.01',float(b[0]) if b else 'FAIL',flush=True)
for th in ['0.2','0.25']:
    b=run(mpf('1e-9'),th,K3=mpf('20.01'),MINE=True); print('1e-9',th,'K20.01 MINE',float(b[0]) if b else 'FAIL',flush=True)
    b=run(mpf('1e-9'),th,K3=mpf('20.01'),K5=mpf(3000)); print('1e-9',th,'K20.01 K5x3',float(b[0]) if b else 'FAIL',flush=True)
