# Run the INDEPENDENT verifier's budget (verify/v_budget.py, its own constants) with zeta = eps^alpha (alpha = 2/3 original, 0.832 improved).
import os
from mpmath import mpf
here=os.path.dirname(os.path.abspath(__file__))
for cand in ['../../verify/v_budget.py','../verify/v_budget.py']:
    p=os.path.join(here,cand)
    if os.path.exists(p): break
src=open(p).read().replace("zeta=eps**(mpf(2)/3)","zeta=eps**ALPHA")
keep=[]
for L in src.split('\n'):
    if L.startswith(('print','for ','lo','hi','res','if __name__')): break
    keep.append(L)
ns={'ALPHA':mpf(2)/3}; exec('\n'.join(keep),ns)
for a in [mpf(2)/3, mpf('0.832')]:
    ns['ALPHA']=a
    for le in [-44,-37,-36]:
        r=ns['total'](mpf(le)); print('alpha',float(a),'eps=1e%d'%le,'->',tuple(str(x)[:12] if not isinstance(x,dict) else x for x in r))
    lo,hi=mpf(-120),mpf(-1)
    for _ in range(80):
        mid=(lo+hi)/2; r=ns['total'](mid)
        if r[0]<0 and all(r[1].values() if isinstance(r[1],dict) else [True]) : lo=mid
        else: hi=mid
    print('  verifier-budget eps0 = 10^%.4f'%float(lo))
