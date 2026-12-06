# Error budget for Theorem T_t (T_GEN.md): first-order stability of the per-root sums for general t >= 4.
# Every line mirrors a numbered inequality in T_GEN.md. Per-root bounds are LINEAR in (b_i, rho, R_{t-1}, R_t, R_1, P, d),
# so root averages are obtained by inserting the averaged quantities (T_GEN (2.6)-(2.8)).
# Even t: test h = u^t (1-u) (c_t = 1, c_{t+1} = -1).  Odd t: h = c0 + c1 u + c_{t-1}u^{t-1} + c_t u^t + c_{t+1}u^{t+1} >= 0 on [-1,1],
# chosen by an LP against this very budget (signs c0>=0, c1<=0, c_{t-1}>=0, c_t>=0, c_{t+1}<=0), then certified exactly (rational coeffs, sympy count_roots on [-1,1] == 0 and h(0) > 0).
from mpmath import mp, mpf, cbrt, sqrt
mp.dps=max(mp.dps,40)
SHARP=False
SPLIT=False   # candidate: split rho into sigma (kappa_{t-1} deficit), tau (|kappa_t - 2|), nu (= rho, non-class mass); see paper Sec. 'split'
def quantities(t, eps, alpha):
    eps=mpf(eps); zeta=eps**alpha; epsp=eps+mpf('1.5')*sqrt(zeta); eta=cbrt(epsp)
    invD=2*eps                                     # DS step 1
    eta0=cbrt(eps); omega=15*eta                   # (2.1)
    lamC=6*eta0+mpf('61.5')*eta0+1000*t*eps+3*invD # (2.4)
    beta0=44*eps/zeta+1000*t*eps                   # (2.5)
    bl=mpf('1.2')*beta0; bt=beta0                  # (2.6): b_m (m<=t-1) avg <= 1.2 beta0, b_t avg <= beta0
    rho=lamC+56*eta+zeta+6*t*eps+bl+bt             # (2.3) average
    Rt1=rho; Rt=mpf('3.1')*rho; R1=rho             # (2.7)
    d=(t-1)*bl+(t-3)*zeta                          # (2.8) D-set, normalised by Δ^{t-1}
    # SPLIT (candidate). Pointwise: sigma(v) := 20eta+zeta+2t eps+b_{t-1}(v) >= 1-kappa_{t-1}(v)  [Σ_B m/Δ' and 8eps'<=eta];
    # tau(v) := lamC+36eta+zeta+4t eps+b_{t-1}(v)+b_t(v) >= |kappa_t(v)-2|  [|B|-|Bad∩N_t| below; |C|-k_{t-1} above];
    # nu(v) := rho(v) >= Δ^{1-t}(k_{>=t+1}+|C∩N_t\B|).  Averages below; neighbour averages as (2.7): R_1,R_{t-1} <= avg, R_t <= 3.1 avg.
    sig=20*eta+zeta+2*t*eps+bl
    tau=lamC+36*eta+zeta+4*t*eps+bl+bt
    sig_max=20*eta+zeta+2*t*eps+beta0
    # per-root deviation terms (|x - x*| <= 9|a-tau*| + 3 sigma(v) + 2 sigma(w) + tau(w)):
    devN=(3*sig+2*sig+tau) if SPLIT else (3*rho+4*Rt1)            # on N (w at level t-1), averaged
    devB=(mpf('6.3')*sig+mpf('3.1')*(2*sig+tau)) if SPLIT else (mpf('6.3')*rho+4*Rt)   # on B (|B|<=2.1, R_t<=3.1 avg)
    dev1=(18*sig+6*(2*sig+tau)) if SPLIT else (18*rho+24*R1)       # M_1 (x <= 9a-3+dev, times 6)
    kap=sig if SPLIT else rho                                      # 1-kappa_{t-1}(v) and walk-mass loss in M_{t-1}
    xB=6*mpf(-0.5)**t; xN=6*mpf(-0.5)**(t-1)
    aB=mpf(1)/3+mpf(2)/3*mpf(-0.5)**t
    # Lemma P_t (3.1)-(3.4)
    delta=mp.expm1((t-1)*mp.log1p(2*eta+zeta))   # E934-7 6a: no cancellation at large t
    eP=invD+mpf('12.8')*epsp+omega+mpf('4.8')*eta+mpf('6.5')*zeta
    P=2*(mpf('3.1')*delta+(t-1)*eP)+((sig+rho+sig) if SPLIT else (2*rho+Rt1))+zeta+mpf('1.01')*invD+6*aB*eta
    side=dict(eps=eps<=mpf(1)/60, zeta=zeta<=mpf(1)/20, eta=eta<=mpf(1)/60, sc=mpf('3.5')*epsp+mpf('1.4')*zeta<=mpf('0.2')*eta,
              lamC=lamC<=mpf('0.1'), beta0=beta0<=mpf('0.5'), Dlarge=invD<=mpf(1)/324)
    return locals()
def sums(q):
    t=q['t']; xB,xN=q['xB'],q['xN']; eta,zeta,epsp,eps=q['eta'],q['zeta'],q['epsp'],q['eps']
    P,rho,Rt1,Rt,R1,d,bl,bt,lamC=q['P'],q['rho'],q['Rt1'],q['Rt'],q['R1'],q['d'],q['bl'],q['bt'],q['lamC']
    # SHARP (paper, candidate): |x| <= Xm := 9 + lamC + 3*rho_max instead of 12.1, using kappa_{t-1}(v) >= 1 - rho(v),
    # kappa_t(w) - 2 kappa_{t-1}(w) <= |C|/Δ^{t-1} <= 3 + lamC, and rho(v) <= rho_max := lamC+56eta+zeta+6t eps+2 beta0 (b_m(v) <= beta0 pointwise).
    if SHARP:
        rho_max=lamC+56*eta+zeta+6*t*eps+2*q['beta0']; Xm=9+lamC+3*(q['sig_max'] if SPLIT else rho_max)
    else:
        Xm=mpf('12.1')
    X2=Xm**2; KB=Xm+abs(xB); KN=Xm+abs(xN); gx=mpf('6.2')+Xm
    # (4.0) M_0 upper
    M0u=(6+lamC)**2
    # (4.1) M_1 lower (edge lemma_t)
    devN,devB,dev1,kap=q['devN'],q['devB'],q['dev1'],q['kap']
    M1l=9*(1-zeta-bl)-54*(epsp+(t-1)*zeta)-dev1
    # (4.2) M_{t-1} upper
    Mt1u=xN**2+(X2-xN**2+(0 if SHARP else KN**2))*(kap+zeta+d)+KN*(9*P+devN)
    # (4.3) M_t upper
    lamB=19*eta+zeta+8*epsp+2*t*eps+mpf('0.6')*bt+d
    Mtu=xB**2+(X2-xB**2)*lamB+KB*(mpf('0.5')+eta)*(9*P+devB)+(KB if SHARP else mpf('13.4'))*KB*zeta
    # (4.4) M_{t+1} lower
    SN=1-19*eta-zeta-8*epsp-2*t*eps-bl-mpf('0.6')*bt
    SB=1-10*eta-2*eps-2*bt
    Mt2l=(mpf('0.5')-eta)*(1-zeta)*(xN**2*SN+xB**2*SB)-xN**2*d-abs(xN)*(9*P+devN)-abs(xB)*(mpf('0.5')+eta+zeta)*(9*P+devB)
    cD=(2**(t+3)+6)*mpf('1.01')*q['invD']
    errG_unit=gx*(cD+6*rho)                # (1.4) per unit of Σ|c_j|
    return dict(M0u=M0u,M1l=M1l,Mt1u=Mt1u,Mtu=Mtu,Mt2l=Mt2l,errG_unit=errG_unit)
def total_even(t,eps,alpha,verbose=False):
    q=quantities(t,eps,alpha); s=sums(q)
    main=s['Mtu']-s['Mt2l']; tot=main+2*s['errG_unit']
    if verbose:
        print(f"  t={t} eps={float(eps):.3e} alpha={float(alpha):.3f} eta={float(q['eta']):.3e} rho={float(q['rho']):.3e} P={float(q['P']):.3e}")
        print(f"   M_t<={float(s['Mtu']):.6f} (formal {float(q['xB']**2):.6f})  M_t+1>={float(s['Mt2l']):.6f} (formal {90*4.0**-t:.6f})  errG={float(2*s['errG_unit']):.3e}  TOTAL {float(tot):.6f} (formal {-54*4.0**-t:.6f})")
    return tot,q
def eps0(fun,lo=-300,hi=-1,iters=70):
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(iters):
        mid=(lo+hi)/2
        tot,q=fun(mpf(10)**mid)
        good=tot<0 and all(q['side'].values())
        if good: lo=mid
        else: hi=mid
    return lo
if __name__=='__main__':
    import numpy as np
    print("Even t, h = u^t(1-u). Formal check (eps -> 0):")
    for t in [4,6,8]: total_even(t,mpf('1e-250'),mpf('0.83'),True)
    res={}
    for t in [4,6,8,10,12]:
        best=(mpf(-999),None)
        for a in np.linspace(0.70,0.95,51):
            l=eps0(lambda e: total_even(t,e,mpf(a)))
            if l>best[0]: best=(l,mpf(a))
        l,a=best
        # quote the next integer power of ten below the threshold, check margin there
        c=mpf(10)**(int(mp.floor(l))) 
        tot,q=total_even(t,c,a)
        print(f"t={t}: best alpha={float(a):.3f}  eps0=10^{float(l):.3f}  quoted c_t=1e{int(mp.floor(l))}: total {float(tot):.4e} (formal {-54*4.0**-t:.4e}) side {all(q['side'].values())}")
        total_even(t,c,a,True); res[t]=(l,a)
