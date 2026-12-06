# t=3 budget with zeta = eps^alpha instead of eps^(2/3) (Theorem G holds for any 0<zeta<=1/20; nothing else in
# T_STABILITY uses the specific exponent). Same audited formulas otherwise.
from mpmath import mp, mpf
src=open('../tstab_budget.py').read().split('print("Formal check')[0]
src=src.replace("def budget(eps, verbose=False):","def budget(eps, verbose=False, alpha=mpf(2)/3):")
src=src.replace("zeta=eps**(mpf(2)/3)","zeta=eps**alpha")
ns={}; exec(src,ns); budget=ns['budget']
def eps0(alpha):
    lo,hi=mpf(-200),mpf(-1)
    for _ in range(80):
        mid=(lo+hi)/2
        try: ok=budget(mpf(10)**mid,alpha=alpha)[0]<0
        except AssertionError: ok=False
        if ok: lo=mid
        else: hi=mid
    return lo
best=None
for a in [mpf(2)/3,mpf('0.75'),mpf('0.8'),mpf(6)/7,mpf('0.875'),mpf('0.9'),mpf('0.95')]:
    l=eps0(a); t,d=budget(mpf(10)**l*mpf('0.99'),alpha=a)
    side=(d['zeta']<=mpf(1)/20, d['eta']<=mpf(1)/60, 3.5*d['epsp']+1.4*d['zeta']<=0.2*d['eta'], d['lamC']<=mpf('0.1'), 2*mpf(10)**l+d['beta0']<=2)
    print(f"alpha={float(a):.4f}: eps0=10^{float(l):.3f}  eta={float(d['eta']):.2e} beta0={float(d['beta0']):.2e} side conditions {all(side)}")
print("fine sweep")
import numpy as np
bl=(-999,None)
for a in np.linspace(0.76,0.85,46):
    l=eps0(mpf(a))
    if l>bl[0]: bl=(l,a)
a=mpf(bl[1]); print(f"best alpha={float(a):.4f} eps0=10^{float(bl[0]):.3f}")
for q in [mpf('1e-37'),mpf(10)**mpf('-36.5')]:
    t,d=budget(q,True,alpha=a); print("  at",q,"total",float(t))
