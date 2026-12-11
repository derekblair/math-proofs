# CANDIDATE (not peer reviewed). L1/L2 ("soft window") t=3 budget: notes/L2.md sections L1-L6.
# Weighted setting of WEIGHTED.md (S = V(H), per-root zeta_v, fixed theta, good/low roots) but the balanced set B is
# defined at a FIXED width eta1, and every use of the window width is replaced by L1 deviation sums
#   Lw = sum_B |w - j/2| /(j Delta^2) <= kL*sqrt(eps') + kL2*eps'   (L1 lemma, from S2', S3', Cauchy-Schwarz)
#   Lm = sum_B (j/2 - m)^+ /(j Delta^2) <= Lw + KB*eps'
#   U  = #unbalanced/Delta^3 <= 2 eps'/(eta1^2 (1-zeta)^2)  (branch 2 empty: eta1 <= 2 theta)
from mpmath import mp, mpf, sqrt, log10
mp.dps=40
K_C0=mpf(44); K_OUT=mpf(2000); EAP=mpf(1)
LOWBOUND=mpf('1.5')*169; RHO_LOW=mpf('3.1')
def consts(theta,eta1,zc,epsp_cap,invD):
    q=1-zc
    Kwm=(16/q**2+2/q)/theta                       # L1(c): sum_{A'}(w-m) <= Kwm eps' Delta^3
    e_up=min(mpf(1),mpf('0.5')+zc+2*invD+(8+Kwm)*epsp_cap)   # L1(d): |E_H(A')|/Delta^3
    kL=sqrt(2*e_up)/((mpf('0.5')-eta1)*q**2)
    kL2=1/(theta*q**3*(mpf('0.5')-eta1))+2*eta1/((mpf('0.5')-eta1)**2*q**2)
    KB=(16/q**3+2/q**2)/(mpf('0.5')-eta1)         # L1(e): sum_B (w-m) <= KB eps' j Delta^2
    KU=2/(eta1**2*q**2)                            # L1(f)
    return dict(Kwm=Kwm,e_up=e_up,kL=kL,kL2=kL2,KB=KB,KU=KU)
def root_quantities(eps,s,ep,zeta,lam,C,eta1,invD,eps_root=None):
    """per-root primitive bounds; affine nondecreasing in (s=sqrt(eps'), ep=eps', zeta) [L2]"""
    Lw=C['kL']*s+C['kL2']*ep
    Lm=Lw+C['KB']*ep
    U=C['KU']*ep
    om=2*eps+5*ep+2*U+(1+2*eta1)*Lm+mpf('2.11')*zeta     # (L2.1) omega-hat
    d2=zeta+om+Lw+Lm; d3=2*om+2*Lw                         # (L2.3)
    rho=lam+d2+d3
    return dict(Lw=Lw,Lm=Lm,U=U,om=om,d2=d2,d3=d3,rho=rho)
def lamC_of(eps,theta,eta1):
    invD=2*eps; z0=mpf('2.1')*eps                          # max root: eps'=eps, zeta0<=2.1 eps (S1)
    C=consts(theta,eta1,z0,eps,invD)
    r=root_quantities(eps,sqrt(eps),eps,z0,0,C,eta1,invD)
    return invD+2*r['Lw']+4*r['om']/(1-z0)+K_OUT*eps       # (L2.4)
def phi_good(eps,s,ep,zeta,rho,R1,R2,R3,r,lam,invD,eta1):
    Lw,Lm,U,om=r['Lw'],r['Lm'],r['U'],r['om']
    u1=invD+ep+mpf('3.9')*zeta+om+Lw+Lm/2                  # (L3.2)
    P=2*u1+mpf('1.5')*rho+R2+2*invD+Lw/2                   # (L3.3)
    M0u=(6+lam)**2
    M1l=9-162*ep-mpf('246.6')*zeta-72*rho-24*R1
    M2u=mpf('2.25')+mpf('14.5')*(9*P+3*rho+4*R2)+169*invD+338*(ep+mpf('1.1')*zeta)+169*rho
    M3u=mpf('0.5625')*(1+Lw)+mpf('0.5')*mpf('13.75')*(9*P+mpf('6.3')*rho+4*R3)+169*Lw \
        +169*(om+mpf('1.1')*zeta)+169*(2*invD+3*ep+mpf('4.2')*zeta+2*rho)
    M4l=mpf('0.5')*mpf('2.25')*(1-2*zeta-om-Lw-Lm)+mpf('0.5')*mpf('0.5625')*(1-zeta-2*eps-5*ep-2*U) \
        -mpf('1.5')*(9*P+3*rho+4*R2)-mpf('0.75')*(9*P+mpf('6.3')*rho+4*R3)-mpf('2.25')*Lm
    c=[mpf(1)/16,mpf(-1)/2,mpf(15)/16,mpf(1)/2,mpf(-1)]
    return c[0]*M0u+c[1]*M1l+c[2]*M2u+c[3]*M3u+c[4]*M4l, dict(P=P,M=(M0u,M1l,M2u,M3u,M4l))
def budget(eps,zstar,theta=mpf('0.2'),eta1=mpf('0.1'),verbose=False,lam_override=None):
    eps=mpf(eps); zstar=mpf(zstar); theta=mpf(theta); eta1=mpf(eta1)
    invD=2*eps; n_lo=3-2*eps
    phi=(K_C0/zstar+K_OUT)*eps/n_lo
    if phi>=mpf('0.5'): return mpf(10),dict(phi_lt_half=False)
    lam=lamC_of(eps,theta,eta1) if lam_override is None else lam_override(eps)
    zbar=(K_C0+K_OUT*zstar)*eps/(n_lo*(1-phi))
    epbar=eps+EAP/theta*zbar; ep_cap=eps+EAP/theta*zstar
    sbar=sqrt(epbar)                                        # Jensen (sqrt concave)
    C=consts(theta,eta1,zstar,ep_cap,invD)
    r=root_quantities(eps,sbar,epbar,zbar,lam,C,eta1,invD)
    rcap=root_quantities(eps,sqrt(ep_cap),ep_cap,zstar,lam,C,eta1,invD)
    rhobar=r['rho']; extra=RHO_LOW*phi/(1-phi)
    R1=R2=rhobar+extra; R3=mpf('3.1')*(rhobar+extra)
    main,info=phi_good(eps,sbar,epbar,zbar,rhobar,R1,R2,R3,r,lam,invD,eta1)
    rho_S=(1-phi)*rhobar+phi*RHO_LOW
    Gerr=3*(2913*invD+mpf('124.2')*7/6*rho_S)
    total=(1-phi)*main+phi*LOWBOUND+Gerr
    side=dict(theta_ok=(1-theta)*(1-zstar)>=mpf('0.737'), zstar_le_1_20=zstar<=mpf(1)/20,
              eta1_ok=eta1<=min(2*theta,mpf(1)/6), lamC_le_01=lam<=mpf('0.1'),
              B_le_2p1=rcap['Lw']<=mpf('0.05'),            # |B| <= 2(1+Lw)Delta^2 <= 2.1 Delta^2 at every good root
              bal_pos=mpf('0.5')-eps-mpf('2.5')*ep_cap-rcap['U']-(mpf('0.5')+eta1)*rcap['Lm']>=0,
              om_le_1=rcap['om']<=1, eps_small=eps<=mpf(1)/216000,
              phi_monotone_main_neg=main<0, phi_monotone_rho=rhobar<=RHO_LOW,
              z0_lt_zstar=mpf('2.1')*eps<zstar)   # max-root constants dominated by cap constants (Neon E934-9 2.4.3)
    if verbose:
        print(f"eps=1e{float(log10(eps)):.3f} zstar={float(zstar):.2e} eta1={float(eta1)} phi={float(phi):.2e} eps'bar={float(epbar):.3e} sqrt={float(sbar):.3e}")
        print(f"  kL={float(C['kL']):.4f} kL2={float(C['kL2']):.2f} KB={float(C['KB']):.1f} KU={float(C['KU']):.1f} e_up={float(C['e_up']):.6f}")
        print(f"  lamC={float(lam):.3e} Lw={float(r['Lw']):.3e} Lm={float(r['Lm']):.3e} U={float(r['U']):.2e} om={float(r['om']):.3e} rho={float(rhobar):.3e} P={float(info['P']):.3e}")
        print("  M="+" ".join(f"{float(m):.5f}" for m in info['M'])+f"  good {float((1-phi)*main):.6f} low {float(phi*LOWBOUND):.2e} Gerr {float(Gerr):.6f} TOTAL {float(total):.6f}")
        print("  side",side)
    return total,side
def best(eps,**kw):
    b=None
    for k in range(27,260):
        z=mpf(10)**(-mpf(k)/20)
        t,s=budget(eps,z,**kw)
        if all(s.values()) and (b is None or t<b[0]): b=(t,z)
    return b
def threshold(lo=-30,hi=-4,**kw):
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(40):
        mid=(lo+hi)/2; b=best(mpf(10)**mid,**kw)
        if b is not None and b[0]<0: lo=mid
        else: hi=mid
    return lo
if __name__=='__main__':
    print("formal limit (-81/64 = -1.265625):"); budget(mpf('1e-80'),mpf('1e-30'),verbose=True)
    for e1 in ('0.05','0.1','1/6'):
        eta1=mpf(1)/6 if e1=='1/6' else mpf(e1)
        lo=threshold(eta1=eta1); b=best(mpf(10)**lo*mpf('0.999'),eta1=eta1)
        print(f"\n== theta=1/5 eta1={e1}: eps0 = 10^{float(lo):.4f}  zstar {float(b[1]):.2e}")
        budget(mpf(10)**lo*mpf('0.999'),b[1],eta1=eta1,verbose=True)
        for e in (-12,-11):
            bb=best(mpf(10)**e,eta1=eta1)
            if bb: print(f" at eps=1e{e}:"); budget(mpf(10)**e,bb[1],eta1=eta1,verbose=True)
