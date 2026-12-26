# CANDIDATE: split rho into sigma (deficit of kappa_{t-1}), tau (|kappa_t - 2|) and nu (= old rho: non-class mass, k_{>=t+1}).
# t >= 4: tstab_t_budget.SPLIT=True on top of SHARP=True (|x| <= 9 + lamC + 3 sigma_max).  t = 3: the audited T_STABILITY budget
# (tstab_budget.py formulas, copied verbatim below) with the same split; X_m sharpening is NOT applied at t = 3.
import numpy as np, sympy as sp
from mpmath import mpf, mp, cbrt, sqrt
import tstab_t_budget as tb
import tstab_t_odd as od
mp.dps=120
# ---------------- t = 3 ----------------
def budget3(eps, alpha=mpf(2)/3, split=False):
    eps=mpf(eps); zeta=eps**alpha; epsp=eps+mpf('1.5')*sqrt(zeta); eta=cbrt(epsp)
    invD=2*eps; eta0=cbrt(eps); omega0=15*eta0; omega=15*eta
    lamC=6*eta0+mpf("4.1")*omega0+2000*eps+3*invD
    beta0=44*eps/zeta+2000*eps
    b1=b2=mpf('1.2')*beta0; b3=beta0
    rho=lamC+50*eta+zeta+b2+b3                 # nu: unchanged role (k_{>=4}, |C∩N_3\B|, Σ(p-1), non-geodesic walks, Lemma P non-target)
    R1=R2=rho; R3=mpf('3.1')*rho
    if split:
        sig=18*eta+zeta+b2                     # 1-kappa_2(v) <= sigma(v): (2.2) #{x in A_2 with H-nbr in B} >= (1-18eta-zeta)Δ^2, minus b_2
        tau=lamC+32*eta+zeta+b2+b3             # |kappa_3-2| <= tau: |B| >= 2(1-16eta)Δ^2 minus b_3; kappa_3 <= |C|/Δ^2-kappa_2 <= 2+lamC+sigma
        dev2=3*sig+(2*sig+tau)                 # |x-1.5|  <= 9|a-1/2| + dev2 (averaged; R_2 <= avg)
        dev3=mpf('6.3')*sig+mpf('3.1')*(2*sig+tau)   # |x+0.75| part: 6.3 sigma(v) + Σ_B (2 sigma + tau)(w)/Δ^2, R_3 <= 3.1 avg
        dev1=18*sig+6*(2*sig+tau)              # M_1: -6 * (3 sigma(v) + (2 sigma + tau)(w))
        PR2=sig                                # Lemma P: kappa_2(x) >= 1 - sigma(x) at each x  (the 1.5 rho term is kept as 1.5 nu)
    else:
        dev2=3*rho+4*R2; dev3=mpf('6.3')*rho+4*R3; dev1=18*rho+24*R1; PR2=R2
    u1=mpf('3.6')*eta+mpf('5.4')*zeta+epsp+omega+invD
    P=2*u1+mpf('1.5')*rho+PR2+2*invD+mpf('1.5')*eta
    M0u=(6+lamC)**2
    M1l=9-162*epsp-mpf('246.6')*zeta-9*b1-54*rho-dev1
    M2u=mpf('2.25')+mpf('14.5')*(9*P+dev2)+169*invD+338*(epsp+mpf('1.1')*zeta)+169*rho
    M3u=(mpf('0.5625')+3*eta)+(mpf('0.5')+eta)*mpf('13.75')*(9*P+dev3)+169*(omega+mpf('1.1')*zeta)+169*(2*invD+3*epsp+mpf('4.2')*zeta+2*rho)
    br_err=mpf('2.25')*(4*eta+zeta+omega+b2+b3/2)+mpf('0.5625')*(10*eta+2*b3)+3*(9*P+dev2)+mpf('1.5')*(9*P+dev3)
    if not br_err<mpf('2.8125'): return mpf(1),None
    M4l=(mpf('0.5')-eta-zeta/2)*mpf('2.8125')-mpf('0.5')*br_err-169*(b1+b2)
    c=[mpf(1)/16,mpf(-1)/2,mpf(15)/16,mpf(1)/2,mpf(-1)]
    main=c[0]*M0u+c[1]*M1l+c[2]*M2u+c[3]*M3u+c[4]*M4l
    tot=main+sum(abs(x) for x in c)*(2913*invD+mpf("124.2")*7/6*rho)
    side=(eps<=mpf(1)/60, zeta<=mpf(1)/20, eta<=mpf(1)/60, mpf('3.5')*epsp+mpf('1.4')*zeta<=mpf('0.2')*eta, lamC<=mpf('0.1'), 2*eps+beta0<=2)
    return tot, all(side)
def eps0_3(alpha,split):
    lo,hi=mpf(-200),mpf(-1)
    for _ in range(80):
        mid=(lo+hi)/2; tot,ok=budget3(mpf(10)**mid,alpha,split)
        if tot<0 and ok: lo=mid
        else: hi=mid
    return lo
print("t=3 (T_STABILITY budget; c = (1/16,-1/2,15/16,1/2,-1)); formal check eps->0:",float(budget3(mpf('1e-200'),split=True)[0]),"(-81/64 =",-81/64,")",flush=True)
for split in (False,True):
    l23=eps0_3(mpf(2)/3,split)
    best=max((eps0_3(mpf(a),split),a) for a in np.linspace(0.76,0.88,49))
    print(f"  {'SPLIT   ' if split else 'BASELINE'}: zeta=eps^(2/3): eps0=10^{float(l23):.3f};  best alpha={best[1]:.4f}: eps0=10^{float(best[0]):.3f}",flush=True)
    for k in (int(mp.floor(l23))-1, int(mp.floor(best[0]))-1, int(mp.floor(best[0]))):
        for a in (mpf(2)/3, mpf(best[1])):
            tot,ok=budget3(mpf(10)**k,a,split); print(f"     eps=1e{k} alpha={float(a):.4f}: total {float(tot):.4f} side {ok}")
# ---------------- t >= 4 ----------------
def best_even(t):
    b=(mpf(-999),None)
    for a in np.linspace(0.78,0.92,29):
        l=tb.eps0(lambda e: tb.total_even(t,e,mpf(a)))
        if l>b[0]: b=(l,mpf(a))
    return b
def best_lp(t):
    best=None
    for a in [0.82,0.83,0.84,0.85,0.86,0.87]:
        a=mpf(a); l=mpf(-40-5*t)
        for it in range(3):
            q,w=od.coeffs_bounds(t,mpf(10)**l,a); c=od.lp(t,[float(x) for x in w]); cr,mn=od.certify(t,c); assert mn>0
            l=tb.eps0(lambda e: od.total_fixed(t,cr,e,a),lo=-400,hi=-1)
        if best is None or l>best[0]: best=(l,a,cr,mn)
    return best
def fam(t):
    q=sp.Rational(1,4**t); return [3*(t-2)*q, -12*(t-1)*q, sp.Integer(1), 12*(t-1)*q, sp.Integer(-1)]
tb.SHARP=True; tb.SPLIT=True
print("t>=4, SHARP+SPLIT (candidate). Thresholds eps0 (alpha optimised); quoted c_t = 10^(floor(eps0)-1), budget re-checked there.",flush=True)
for t in range(4,13):
    cands=[]
    if t%2==0:
        l,a=best_even(t); cands.append(('u^t(1-u)',l,lambda e,a=a,t=t: tb.total_even(t,e,a)))
    l,a,cr,mn=best_lp(t); cands.append(('LP',l,lambda e,a=a,cr=cr,t=t: od.total_fixed(t,cr,e,a)))
    if t%2==1:
        bb=max((tb.eps0(lambda e,al=al: od.total_fixed(t,fam(t),e,mpf(al)),lo=-400,hi=-1),al) for al in (0.83,0.84,0.85,0.86))
        cands.append(('h_t^o',bb[0],lambda e,al=bb[1],t=t: od.total_fixed(t,fam(t),e,mpf(al))))
    nm,l,f=max(cands,key=lambda c:c[1]); k=int(mp.floor(l))-1; tot,q=f(mpf(10)**k)
    print(f"  t={t}: "+"; ".join(f"{n} 10^{float(x):.2f}" for n,x,_ in cands)+f"  -> quoted c_t=1e{k} via {nm}: total {float(tot):.4e} (formal {-54*4.0**-t:.4e}) side {all(q['side'].values())}",flush=True)
print("uniform (alpha=0.85, 300 digits, u^t(1-u) for even t, h_t^o for odd t):",flush=True)
for (A,Bc) in [(mpf('4.3'),24),(mpf('4.2'),23),(mpf('4.2'),22),(mpf('4.1'),22),(mpf('4.1'),21),(mpf('4.0'),21)]:
    worst=None; ok=True
    for t in range(4,201):
        mp.dps=300
        e=mpf(10)**(-(A*t+Bc)); tot,q=(tb.total_even(t,e,mpf('0.85')) if t%2==0 else od.total_fixed(t,fam(t),e,mpf('0.85')))
        mp.dps=120
        if not (tot<0 and all(q['side'].values())): ok=False; print(f"  10^-({A}t+{Bc}): FAIL at t={t}",flush=True); break
        r=tot*mpf(4)**t/54
        if worst is None or r>worst[0]: worst=(r,t)
    if ok: print(f"  10^-({A}t+{Bc}) valid for all 4<=t<=200; worst normalised total {float(worst[0]):.4f} at t={worst[1]}",flush=True)
