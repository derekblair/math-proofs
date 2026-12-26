# Final c_t table for Theorem T_t (T_GEN.md §6). Quoted c_t = 10^(floor(log10 eps0) - 1): one full order of margin below the threshold.
import numpy as np
from mpmath import mpf, mp
from tstab_t_budget import total_even, eps0
import tstab_t_odd as od
mp.dps=120   # after imports (E934-7 6a)
def best_even(t):
    b=(mpf(-999),None)
    for a in np.linspace(0.78,0.90,25):
        l=eps0(lambda e: total_even(t,e,mpf(a)))
        if l>b[0]: b=(l,mpf(a))
    return b
def best_lp(t):
    best=None
    for a in [0.82,0.83,0.84,0.85,0.86]:
        a=mpf(a); l=mpf(-40-5*t)
        for it in range(3):
            q,w=od.coeffs_bounds(t,mpf(10)**l,a); c=od.lp(t,[float(x) for x in w]); cr,mn=od.certify(t,c); assert mn>0
            l=eps0(lambda e: od.total_fixed(t,cr,e,a),lo=-400,hi=-1)
        if best is None or l>best[0]: best=(l,a,cr,mn)
    return best
print("| t | test | alpha | threshold eps0 | quoted c_t | budget at c_t (formal V) | side conds |")
for t in range(4,13):
    rows=[]
    if t%2==0:
        l,a=best_even(t); k=int(mp.floor(l))-1; tot,q=total_even(t,mpf(10)**k,a)
        rows.append(('u^t(1-u)',a,l,k,tot,-54*4.0**-t,all(q['side'].values())))
    l,a,cr,mn=best_lp(t); k=int(mp.floor(l))-1; tot,q=od.total_fixed(t,cr,mpf(10)**k,a)
    V=36*sum(float(c)*(0.25**p) for c,p in zip(cr,[0,1,t-1,t,t+1]))+81*4.0**-t*float(cr[4])
    rows.append(('LP 5-term (h>=0 certified, min %.1e)'%float(mn),a,l,k,tot,V,all(q['side'].values())))
    for r in rows: print(f"| {t} | {r[0]} | {float(r[1]):.3f} | 10^{float(r[2]):.2f} | 1e{r[3]} | {float(r[4]):.3e} ({r[5]:.3e}) | {r[6]} |",flush=True)
    print("   LP h =",[str(x) for x in cr])
print("trend, even t with u^t(1-u):")
for t in [14,16,20,24,30,40]:
    l,a=best_even(t); print(f"  t={t}: eps0=10^{float(l):.2f} (alpha {float(a):.3f})",flush=True)
