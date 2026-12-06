# CANDIDATE (not peer reviewed). Weighted / full-V(H) error budget for the t=3 Krein test.
# S = V(H) (no core cut-off), per-root zeta_v = 1 - deg_H(v)/Delta, fixed theta, good/low root split.
# Mirrors notes/WEIGHTED.md section numbers W1-W8. Base formulas: tstab_budget.py (T_STABILITY.md sections 1-4) with b_i = 0.
from mpmath import mp, mpf, cbrt, log10
mp.dps=40
K_C0=mpf(44); K_OUT=mpf(2000)     # DS step 3: sum_{C0}(Delta-deg_H) <= 44 eps Delta^3 ; DS step 5: |V(H)\C0| <= 2000 eps Delta^2 (same constants as tstab_budget.py)
LOWBOUND=mpf('1.5')*169            # W5: low root, sum_{c_j>0} c_j * max x^2
RHO_LOW=mpf('3.1')                 # W4: rho(w) for low roots
EAP=mpf(1)                         # W1: |E_H(A')| <= J*Delta'^2 <= Delta^3 (Neon E934-8 1.2; was 1.5 = CCJK bound)
def phi_good(eps,eta,zeta,epsp,rho,R1,R2,R3,eta_cap,lamC,invD):
    """per-root first-order bound (T_STABILITY 4.0-4.4 with b_i=0); affine and nondecreasing in its error args.
       The single product (1/2+eta)*(...) uses the cap eta<=eta_cap."""
    omega=15*eta
    u1=mpf('3.6')*eta+mpf('5.4')*zeta+epsp+omega+invD
    P=2*u1+mpf('1.5')*rho+R2+2*invD+mpf('1.5')*eta
    M0u=(6+lamC)**2
    M1l=9-162*epsp-mpf('246.6')*zeta-72*rho-24*R1
    M2u=mpf('2.25')+mpf('14.5')*(9*P+3*rho+4*R2)+169*invD+338*(epsp+mpf('1.1')*zeta)+169*rho
    M3u=(mpf('0.5625')+3*eta)+(mpf('0.5')+eta_cap)*mpf('13.75')*(9*P+mpf('6.3')*rho+4*R3) \
        +169*(omega+mpf('1.1')*zeta)+169*(2*invD+3*epsp+mpf('4.2')*zeta+2*rho)
    br_err=mpf('2.25')*(4*eta+zeta+omega)+mpf('0.5625')*(10*eta)+3*(9*P+3*rho+4*R2)+mpf('1.5')*(9*P+mpf('6.3')*rho+4*R3)
    M4l=(mpf('0.5')-eta-zeta/2)*mpf('2.8125')-mpf('0.5')*br_err
    c=[mpf(1)/16,mpf(-1)/2,mpf(15)/16,mpf(1)/2,mpf(-1)]
    return c[0]*M0u+c[1]*M1l+c[2]*M2u+c[3]*M3u+c[4]*M4l, dict(P=P,M=(M0u,M1l,M2u,M3u,M4l))
def budget(eps,zstar,theta=mpf('0.2'),lam_override=None,eta_fn=None,verbose=False):
    eta_fn=eta_fn or cbrt
    eps=mpf(eps); zstar=mpf(zstar); theta=mpf(theta)
    invD=2*eps                                           # DS1
    eta0=cbrt(eps); lamC=6*eta0+mpf('4.1')*15*eta0+K_OUT*eps+3*invD if lam_override is None else lam_override(eps)  # (2.4)
    n_lo=3-2*eps                                         # |V(H)| >= 2|E(H)|/Delta >= (3-2eps)Delta^2
    phi=(K_C0/zstar+K_OUT)*eps/n_lo                      # W3: fraction of low roots
    if phi>=mpf('0.5'): return mpf(10), dict(phi_lt_half=False)
    # W2: sum over good roots of zeta_v: C0 part <= 44 eps Delta^3, outside-C0 good roots each <= zstar
    zbar=(K_C0+K_OUT*zstar)*eps/(n_lo*(1-phi))
    epsbar=eps+EAP/theta*zbar                            # W1: eps'_v = eps + EAP*zeta_v/theta, averaged
    etabar=eta_fn(epsbar)                                # W4(c): Jensen (concavity of cube root)
    eta_cap=eta_fn(eps+EAP/theta*zstar)             # pointwise cap on good roots
    rhobar=lamC+50*etabar+zbar                           # (2.3) with b=0, averaged over good roots
    extra=RHO_LOW*phi/(1-phi)                            # W4: low roots' rho in the neighbour sums
    R1=R2=rhobar+extra; R3=mpf('3.1')*(rhobar+extra)
    main,info=phi_good(eps,etabar,zbar,epsbar,rhobar,R1,R2,R3,eta_cap,lamC,invD)
    rho_S=(1-phi)*rhobar+phi*RHO_LOW
    Gerr=3*(2913*invD+mpf('124.2')*7/6*rho_S)                # (1.4) averaged over all of S
    total=(1-phi)*main+phi*LOWBOUND+Gerr
    side=dict(theta_ok=(1-theta)*(1-zstar)>=mpf('0.737'), zstar_le_1_20=zstar<=mpf(1)/20,
              eta_cap_le_1_60=eta_cap<=mpf(1)/60,
              sideS5_at_0=mpf('3.5')*eps<=mpf('0.2')*cbrt(eps), sideS5=all(mpf('3.5')*e+mpf('1.4')*z<=mpf('0.2')*cbrt(e) for z in (zstar,) for e in (eps+EAP/theta*z,)),
              lamC_le_01=lamC<=mpf('0.1'), phi_monotone_main_neg=main<0, phi_monotone_rho=rhobar<=RHO_LOW, eps_small=eps<=mpf(1)/216000)
    if verbose:
        print(f"eps=1e{float(log10(eps)):.3f} zstar={float(zstar):.3e} phi={float(phi):.3e} zbar={float(zbar):.3e} eps'bar={float(epsbar):.3e} etabar={float(etabar):.3e} eta_cap={float(eta_cap):.4f}")
        print(f"  lamC={float(lamC):.3e} rhobar={float(rhobar):.3e} Pbar={float(info['P']):.3e}  M="+" ".join(f"{float(m):.5f}" for m in info['M']))
        print(f"  good part {float((1-phi)*main):.6f}  low part {float(phi*LOWBOUND):.3e}  Gerr {float(Gerr):.6f}  TOTAL {float(total):.6f}  side {side}")
    return total, side
def feasible(eps,zstar,**kw):
    t,s=budget(eps,zstar,**kw); return t<0 and all(s.values())
def best_zstar(eps,**kw):
    best=None
    for k in range(400):
        z=mpf(10)**(-mpf(k)/40)
        t,s=budget(eps,z,**kw)
        if all(s.values()) and (best is None or t<best[0]): best=(t,z)
    return best
def threshold(**kw):
    lo,hi=mpf(-40),mpf(-3)
    for _ in range(60):
        mid=(lo+hi)/2; b=best_zstar(mpf(10)**mid,**kw)
        if b is not None and b[0]<0: lo=mid
        else: hi=mid
    return lo
if __name__=='__main__':
    import sys
    print("formal limit check (should be ~ -81/64=-1.265625):"); budget(mpf('1e-80'),mpf('1e-30'),verbose=True)
    for th in ('0.2','0.1'):
        lo=threshold(theta=mpf(th)); b=best_zstar(mpf(10)**lo*mpf('0.999'),theta=mpf(th))
        print(f"\n== theta={th}: eps0 = 10^{float(lo):.4f}  (best zstar {float(b[1]):.3e})")
        budget(mpf(10)**lo*mpf('0.999'),b[1],theta=mpf(th),verbose=True)
        for e in (-18,-17):
            bb=best_zstar(mpf(10)**e,theta=mpf(th)); print(f" at eps=1e{e}:"); budget(mpf(10)**e,bb[1],theta=mpf(th),verbose=True)
