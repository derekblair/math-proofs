# Candidate uniform constant under the SHARP bookkeeping: test c_t = 10^-(a t + b) for 4 <= t <= 200 (300 digits).
from mpmath import mpf, mp
import tstab_t_budget as tb
from tstab_t_odd import total_fixed
import sympy as sp
mp.dps=300; tb.SHARP=True
def fam(t):
    q=sp.Rational(1,4**t); return [3*(t-2)*q, -12*(t-1)*q, sp.Integer(1), 12*(t-1)*q, sp.Integer(-1)]
for (A,Bc) in [(mpf('4.3'),24),(mpf('4.3'),23),(mpf('4.2'),24)]:
    worst=None; ok=True
    for t in range(4,201):
        e=mpf(10)**(-(A*t+Bc)); tot,q=(tb.total_even(t,e,mpf('0.85')) if t%2==0 else total_fixed(t,fam(t),e,mpf('0.85')))
        if not (tot<0 and all(q['side'].values())): ok=False; print(f"10^-({A}t+{Bc}): FAIL at t={t}"); break
        r=tot*mpf(4)**t/54
        if worst is None or r>worst[0]: worst=(r,t)
    if ok: print(f"10^-({A}t+{Bc}) valid for all 4<=t<=200 (SHARP); worst normalised total {float(worst[0]):.4f} at t={worst[1]}",flush=True)
