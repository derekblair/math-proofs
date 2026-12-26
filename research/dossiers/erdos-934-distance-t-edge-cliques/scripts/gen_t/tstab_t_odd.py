# Odd t >= 5: choose h = c0 + c1 u + c_{t-1}u^{t-1} + c_t u^t + c_{t+1}u^{t+1} (c_{t+1} = -1) by LP against the explicit budget of
# tstab_t_budget.py, certify h >= 0 on [-1,1] EXACTLY (rational coefficients, sympy real-root isolation), then bisect eps with h fixed.
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from scipy.optimize import linprog
from mpmath import mpf, mp
from tstab_t_budget import quantities, sums, eps0
U=np.cos(np.linspace(0,np.pi,6001))
def coeffs_bounds(t,eps,alpha):
    q=quantities(t,eps,alpha); s=sums(q); E=s['errG_unit']
    return q,[s['M0u']+E, s['M1l']-E, s['Mt1u']+E, s['Mtu']+E, s['Mt2l']-E]
def lp(t,w):
    Aub=-np.stack([U**0, -U, U**(t-1), U**t],1); bub=-(U**(t+1))
    cost=np.array([w[0],-w[1],w[2],w[3]],dtype=float)
    r=linprog(cost,A_ub=Aub,b_ub=bub,bounds=[(0,50)]*4,method='highs')
    c=r.x; return [c[0],-c[1],c[2],c[3],-1.0]
def certify(t,c):
    u=sp.symbols('u'); cr=[sp.Rational(Fr(x).limit_denominator(10**8)) for x in c]
    cr[0]+=sp.Rational(1,10**7)
    h=cr[0]+cr[1]*u+cr[2]*u**(t-1)+cr[3]*u**t+cr[4]*u**(t+1)
    assert cr[0]>=0 and cr[1]<=0 and cr[2]>=0 and cr[3]>=0 and cr[4]<0, cr      # E934-7 6b: sign pattern used by total_fixed
    assert sp.Poly(h,u).count_roots(-1,1)==0 and h.subs(u,0)>0                 # exact: no root in [-1,1] and positive => h>0 on [-1,1]
    crit=[r for r in sp.Poly(sp.diff(h,u),u).real_roots() if -1<=r<=1]
    vals=[h.subs(u,x) for x in [-1,1]]+[h.subs(u,r) for r in crit]
    mn=min(sp.N(v,30) for v in vals)
    return cr, mn
def total_fixed(t,cr,eps,alpha):
    assert cr[0]>=0 and cr[1]<=0 and cr[2]>=0 and cr[3]>=0 and cr[4]<0
    q,w=coeffs_bounds(t,eps,alpha)
    tot=sum(mpf(int(c.p))/mpf(int(c.q))*b for c,b in zip(cr,w))
    return tot,q
if __name__=='__main__':
    import sys
    ts=[int(x) for x in sys.argv[1:]] or [3,5,7,9,11]
    for t in ts:
        best=None
        for a in [0.82,0.83,0.84,0.85]:
            a=mpf(a); l=mpf(-40-5*t)
            for it in range(3):
                q,w=coeffs_bounds(t,mpf(10)**l,a)
                c=lp(t,[float(x) for x in w]); cr,mn=certify(t,c)
                assert mn>0, (t,mn)
                l=eps0(lambda e: total_fixed(t,cr,e,a),lo=-400,hi=-1)
            if best is None or l>best[0]: best=(l,a,cr,mn)
        l,a,cr,mn=best
        formal=36*sum(float(c)*(0.25**k) for c,k in zip(cr,[0,1,t-1,t,t+1]))+81*4.0**-t*float(cr[4])
        cq=mpf(10)**int(mp.floor(l)); tot,q=total_fixed(t,cr,cq,a)
        print(f"t={t}: alpha={float(a):.2f} eps0=10^{float(l):.3f}; quoted c_t=1e{int(mp.floor(l))}: total {float(tot):.4e}, side {all(q['side'].values())}; formal V(h)={formal:.4e}; min_[-1,1] h = {float(mn):.3e} (exact certificate)", flush=True)
        print("     h coefficients (c0,c1,c_{t-1},c_t,c_{t+1}) =",[str(x) for x in cr], flush=True)
