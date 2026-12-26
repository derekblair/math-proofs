# Closed-form odd test (T_GEN.md §5): h_t^o(u) = 3(t-2)4^{-t} - 12(t-1)4^{-t}(u - u^t) + u^{t-1} - u^{t+1}.
# Proof of h >= 0 on [-1,1] for odd t >= 13 is in T_GEN §5; here: exact certificate (sympy root isolation) for every odd t in 5..41,
# its formal value V(h) = 36 h(1/4) - 81*4^{-t}, and the budget threshold with h fixed.
import sympy as sp
from mpmath import mpf, mp
import numpy as np
from tstab_t_odd import total_fixed
from tstab_t_budget import eps0
u=sp.symbols('u')
def fam(t):
    q=sp.Rational(1,4**t)
    return [3*(t-2)*q, -12*(t-1)*q, sp.Integer(1), 12*(t-1)*q, sp.Integer(-1)]
for t in range(5,42,2):
    c=fam(t); h=c[0]+c[1]*u+c[2]*u**(t-1)+c[3]*u**t+c[4]*u**(t+1)
    crit=[r for r in sp.Poly(sp.diff(h,u),u).real_roots() if -1<=r<=1]
    mn=min([h.subs(u,x) for x in (-1,1)]+[h.subs(u,r) for r in crit], key=lambda v: sp.N(v,50))
    nonneg = sp.Poly(h,u).count_roots(-1,1)==0 and h.subs(u,0)>0 and sp.N(mn,50)>0   # exact (E934-7 6b)
    V=36*h.subs(u,sp.Rational(1,4))-81*sp.Rational(1,4**t)
    best=(mpf(-999),None)
    for a in np.linspace(0.80,0.88,9):
        l=eps0(lambda e: total_fixed(t,c,e,mpf(a)),lo=-400,hi=-1)
        if l>best[0]: best=(l,a)
    print(f"t={t}: h>=0 on [-1,1] exact: {nonneg} (min {float(sp.N(mn,20)):.3e}); 4^t V = {float(V*4**t):.6f}; threshold eps0=10^{float(best[0]):.2f} (alpha {best[1]:.2f})",flush=True)
