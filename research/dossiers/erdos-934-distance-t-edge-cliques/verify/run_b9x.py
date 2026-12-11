import sys; sys.path.insert(0,'/var/tmp/ver934-9')
from mpmath import mpf
import v_lat_budget as M
R=dict(K3=mpf(132),K5=mpf(3000),strict=True)
for t,k in [(10,10),(20,13),(3,8),(30,16),(16,12)]:
    e=mpf(10)**(-k); r=M.opt(t,e,**R)
    if r is None: print(t,k,"none",flush=True); continue
    v,s,d=M.total(t,e,*r[1],out=True,**R)
    print(f"t={t} 1e-{k} robust total={float(v):.4e} norm={float(v*2**t):.4f} side={s} UB={float(d['UB']):.3e} LB={float(d['LB']):.3e}",flush=True)
# t=3 with Lemma K3 (20.01), strict
print("t=3 eps0 K3=20.01 strict:",float(M.eps0(3,strict=True,K3=mpf('20.01'))),flush=True)
print("t=3 eps0 K3=20.01 strict K5x3:",float(M.eps0(3,strict=True,K3=mpf('20.01'),K5=mpf(3000))),flush=True)
