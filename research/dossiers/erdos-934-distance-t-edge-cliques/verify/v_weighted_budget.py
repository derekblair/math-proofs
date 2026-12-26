# [VER934-4] my own budget for WEIGHTED.md (t=3, S=V(H)). Per-root bound written from T_STABILITY §4 (my round-1 v_budget formulas)
# with b_i = 0; averaging (W4) re-derived: phi_ub, zeta-bar, Jensen eta-bar, rho-bar, neighbour averages, global G-error.
from mpmath import mp, mpf, cbrt, log10
mp.dps=50
def perroot(eta,zeta,ep,rho,R1,R2,R3,eta_cap,lamC,iD,m4w_cap=False):
    om=15*eta
    u1=mpf('3.6')*eta+mpf('5.4')*zeta+ep+om+iD
    P=2*u1+mpf('1.5')*rho+R2+2*iD+mpf('1.5')*eta
    M0=(6+lamC)**2
    M1=9-162*ep-mpf('246.6')*zeta-72*rho-24*R1
    M2=mpf('2.25')+mpf('14.5')*(9*P+3*rho+4*R2)+169*iD+338*(ep+mpf('1.1')*zeta)+169*rho
    M3=mpf('0.5625')+3*eta+(mpf('0.5')+eta_cap)*mpf('13.75')*(9*P+mpf('6.3')*rho+4*R3)+169*(om+mpf('1.1')*zeta)+169*(2*iD+3*ep+mpf('4.2')*zeta+2*rho)
    w4=(mpf('0.5')+eta_cap) if m4w_cap else mpf('0.5')
    M4=(mpf('0.5')-eta-zeta/2)*mpf('2.8125')-w4*(mpf('2.25')*(4*eta+zeta+om)+mpf('0.5625')*10*eta+3*(9*P+3*rho+4*R2)+mpf('1.5')*(9*P+mpf('6.3')*rho+4*R3))
    return M0/16-M1/2+15*M2/16+M3/2-M4
def total(le,zstar,theta=mpf(1)/5,EAP=mpf(1),C3=mpf(44),C5=mpf(2000),m4w_cap=False,lowb=None):
    eps=mpf(10)**le; iD=2*eps; e3=cbrt(eps)
    lamC=6*e3+mpf('4.1')*15*e3+C5*eps+3*iD
    n_lo=3-2*eps
    phi=(C3/zstar+C5)*eps/n_lo
    if phi>=mpf('0.5'): return mpf(10),{'phi<1/2':False},{}
    zbar=(C3+C5*zstar)*eps/(n_lo*(1-phi))
    epbar=eps+EAP*zbar/theta
    etabar=cbrt(epbar); eta_cap=cbrt(eps+EAP*zstar/theta)
    rho_g=lamC+50*etabar+zbar
    ext=mpf('3.1')*phi/(1-phi)
    R1=R2=rho_g+ext; R3=mpf('3.1')*(rho_g+ext)
    main=perroot(etabar,zbar,epbar,rho_g,R1,R2,R3,eta_cap,lamC,iD,m4w_cap)
    low=lowb if lowb is not None else mpf('1.5')*mpf('12.1')**2   # my sharper |x|<=12.1 version; author uses 13^2 -> 253.5
    rhoS=(1-phi)*rho_g+mpf('3.1')*phi
    Gerr=3*(2913*iD+mpf('124.2')*rhoS)
    T=(1-phi)*main+phi*low+Gerr
    side={'phi<1/2':True,'(1-θ)(1-ζ*)>=.737':(1-theta)*(1-zstar)>=mpf('0.737'),'ζ*<=1/20':zstar<=mpf(1)/20,
          'η_cap<=1/60':eta_cap<=mpf(1)/60,'S5 side at cap':3.5*(eps+EAP*zstar/theta)+1.4*zstar<=0.2*eta_cap,
          'S5 side at 0':3.5*eps<=0.2*e3,'λ_C<=0.1':lamC<=mpf('0.1'),'main<0 (φ-monot.)':main<0,'ρ̄_Γ<=3.1':rho_g<=mpf('3.1'),
          'ε<=1/216000':eps<=mpf(1)/216000}
    return T,side,dict(phi=phi,zbar=zbar,epbar=epbar,etabar=etabar,eta_cap=eta_cap,lamC=lamC,rho=rho_g,main=main,Gerr=Gerr)
def best(le,**kw):
    b=None
    for k in range(0,601):
        z=mpf(10)**(-mpf(k)/50)
        T,s,_=total(le,z,**kw)
        if all(s.values()) and (b is None or T<b[0]): b=(T,z)
    return b
def thr(**kw):
    lo,hi=mpf(-40),mpf(-5)
    for _ in range(50):
        mid=(lo+hi)/2; b=best(mid,**kw)
        if b and b[0]<0: lo=mid
        else: hi=mid
    return lo
if __name__=="__main__":
    T,s,q=total(-80,mpf('1e-30')); print("formal limit (expect -81/64=-1.265625):",mp.nstr(T,10))
    for lab,kw in [("author constants (low 253.5, M4 weight 1/2)",dict(lowb=mpf('253.5'))),
                   ("low 1.5*12.1^2",{}),
                   ("conservative M4 weight 1/2+η_cap",dict(lowb=mpf('253.5'),m4w_cap=True)),
                   ("old ε' factor 1.5 (|E_H(A')|<=1.5Δ³)",dict(lowb=mpf('253.5'),EAP=mpf('1.5'))),
                   ("DS3 constant 37",dict(lowb=mpf('253.5'),C3=mpf(37))),
                   ("DS3 x3 =132",dict(lowb=mpf('253.5'),C3=mpf(132))),
                   ("DS5 1000tε=3000",dict(lowb=mpf('253.5'),C5=mpf(3000))),
                   ("θ=1/10",dict(lowb=mpf('253.5'),theta=mpf(1)/10))]:
        t=thr(**kw); print(f"{lab}: eps0 = 10^{mp.nstr(t,6)}")
    for le in (-17,-18,-16.6):
        b=best(mpf(le),lowb=mpf('253.5')); T,s,q=total(mpf(le),b[1],lowb=mpf('253.5'))
        print(f"eps=1e{le}: best z*={mp.nstr(b[1],4)} TOTAL={mp.nstr(T,6)} side_all={all(s.values())}",{k:mp.nstr(v,4) for k,v in q.items()})
    # is the bound negative for every eps<=1e-17 (monotonicity in eps)?
    badl=[le for le in [-17-0.5*i for i in range(60)] if best(mpf(le),lowb=mpf('253.5'))[0]>=0]
    print("eps in [1e-47,1e-17] with best bound >=0:",badl)
    # fixed z* sanity: the quoted z*=2.371e-9 at 1e-17
    T,s,q=total(mpf(-17),mpf('2.371e-9'),lowb=mpf('253.5')); print("at 1e-17, z*=2.371e-9:",mp.nstr(T,6),all(s.values()))
