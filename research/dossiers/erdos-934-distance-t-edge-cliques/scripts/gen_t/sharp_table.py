# Candidate sharpened bookkeeping (paper §7): |x| <= 9 + λ_C + 3ρ_max, K_B, K_N, the G-approximation factor 6.2 + X_m, and
# M_{t-1} without the redundant K_N^2 term (E934-7 remark). Same tests as t_table.py. Compares baseline vs sharp thresholds.
import numpy as np
from mpmath import mpf, mp
import tstab_t_budget as tb
import tstab_t_odd as od
mp.dps=120
from t_table import best_even, best_lp
def fam(t):
    import sympy as sp
    q=sp.Rational(1,4**t); return [3*(t-2)*q, -12*(t-1)*q, sp.Integer(1), 12*(t-1)*q, sp.Integer(-1)]
for sharp in (False,True):
    tb.SHARP=sharp
    print("SHARP" if sharp else "BASELINE",flush=True)
    for t in range(4,13):
        out=[]
        if t%2==0:
            l,a=best_even(t); out.append(f"u^t(1-u) 10^{float(l):.2f}")
        l,a,cr,mn=best_lp(t); out.append(f"LP 10^{float(l):.2f}")
        if t%2==1:
            lo=od.eps0 if False else None
            from tstab_t_budget import eps0
            b=max(eps0(lambda e: od.total_fixed(t,fam(t),e,mpf(al)),lo=-400,hi=-1) for al in (0.83,0.84,0.85))
            out.append(f"h_t^o 10^{float(b):.2f}")
        print(f"  t={t}: "+"; ".join(out),flush=True)
    # uniform check
    okall=True; worst=None
    for t in range(4,201):
        e=mpf(10)**(-(mpf('4.4')*t+25)) if not sharp else mpf(10)**(-(mpf('4.3')*t+24))
        mp.dps=300
        tot,q=(tb.total_even(t,e,mpf('0.85')) if t%2==0 else od.total_fixed(t,fam(t),e,mpf('0.85')))
        mp.dps=120
        r=tot*mpf(4)**t/54
        if not (tot<0 and all(q['side'].values())): okall=False; print("  uniform FAIL t",t); break
        if worst is None or r>worst[0]: worst=(r,t)
    print("  uniform", "10^-(4.4t+25)" if not sharp else "10^-(4.3t+24)", "for 4<=t<=200:", okall, "worst", float(worst[0]), "at t", worst[1],flush=True)
