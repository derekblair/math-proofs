# Check the uniform candidate c_t = 10^-(4.4t+25) against the explicit budget (alpha = 0.85 fixed) for t = 4..200:
# even t with u^t(1-u), odd t with the closed-form h_t^o (odd_family.py). Exact high-precision evaluation of the explicit formulas.
from mpmath import mpf, mp
from tstab_t_budget import total_even
from tstab_t_odd import total_fixed
mp.dps=300   # set AFTER imports (E934-7 6a)
import sympy as sp
def fam(t):
    q=sp.Rational(1,4**t); return [3*(t-2)*q, -12*(t-1)*q, sp.Integer(1), 12*(t-1)*q, sp.Integer(-1)]
worst=None
for t in range(4,201):
    e=mpf(10)**(-(mpf('4.4')*t+25)); a=mpf('0.85')
    tot,q=(total_even(t,e,a) if t%2==0 else total_fixed(t,fam(t),e,a))
    rel=tot*mpf(4)**t/54        # formal value is about -1 in these units
    ok=tot<0 and all(q['side'].values())
    if not ok: print("FAIL at t",t,float(rel)); break
    if worst is None or rel>worst[0]: worst=(rel,t)
    if t in (4,5,10,11,20,50,100,151,200): print(f"t={t}: 4^t*total/54 = {float(rel):.4f}",flush=True)
print("all t=4..200 OK; worst normalised total",float(worst[0]),"at t",worst[1])
