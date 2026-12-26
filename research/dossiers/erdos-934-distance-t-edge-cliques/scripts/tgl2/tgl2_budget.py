# PROBE / CANDIDATE (not reviewed). General-t (t>=4) port of WEIGHTED + L2 (soft window), notes/TGEN_L2.md.
# S = V(H); per-root zeta_v; fixed theta=1/5; eps'_v = eps + zeta_v/theta; B at fixed width eta1;
# L1 deviation sums Lw, Lm = O(sqrt eps'); unbalanced count linear; Bad = empty; D-set handled by its root average.
# Even t: h = u^t(1-u).  Odd t: closed form h_t^o (T_GEN Sec.5), valid for odd t>=5.
from mpmath import mp, mpf, sqrt, log10, floor
mp.dps=300   # Neon E934-11 gap 3: 50 digits underflow 1-2eps at t>=40
K3=mpf(44); KOUT_T=mpf(1000)          # DS(3) degree-deficit constant (hand, general t); DS(5): |V(H)\C0| <= 1000 t eps Delta^{t-1}
RHO_LOW=mpf('3.1')
SHARPEN=True   # Neon E934-10 sharpenings: |x|<=6+lamC; sum_B m = W(B)-sum_B(w-m); M_t cap-j/2 split; exact-M excess (C_A, C_B)
def consts(t,theta,eta1,zc,epc,eps):
    q=1-zc
    Kwm=(16/q**2+2/q)/theta
    e_up=min(mpf(1),mpf('0.5')+zc+2*t*eps+(8+Kwm)*epc)
    kL=sqrt(2*e_up)/((mpf('0.5')-eta1)*q**2)
    kL2=1/(theta*q**3*(mpf('0.5')-eta1))+2*eta1/((mpf('0.5')-eta1)**2*q**2)
    KB=(16/q**3+2/q**2)/(mpf('0.5')-eta1)
    KU=2/(eta1**2*q**2)
    return dict(kL=kL,kL2=kL2,KB=KB,KU=KU,theta=theta,q=q)
def prim(t,eps,s,ep,zeta,lam,C,eta1):
    Lw=C['kL']*s+C['kL2']*ep; Lm=Lw+C['KB']*ep; U=C['KU']*ep
    om=2*eps+5*ep+2*U+(1+2*eta1)*Lm+mpf('2.11')*zeta+2*t*eps
    d2=(om+C['KB']*ep) if SHARPEN else zeta+om+Lw+Lm+2*t*eps   # kappa_{t-1} >= sum_B m/Δ' >= 1-om-KB eps'
    d3=2*om+2*Lw
    return dict(Lw=Lw,Lm=Lm,U=U,om=om,d2=d2,d3=d3,rho=lam+d2+d3)
def lamC_of(t,eps,theta,eta1):
    z0=mpf('1.01')*2*eps/(1-2*eps)**(t-1)
    C=consts(t,theta,eta1,z0,eps,eps); r=prim(t,eps,sqrt(eps),eps,z0,0,C,eta1)
    return 2*2*eps+2*r['Lw']+4*r['om']/(1-z0)+KOUT_T*t*eps, z0
def coeffs(t):
    if t%2==0: return {t:mpf(1),t+1:mpf(-1)}
    k=12*(t-1)*mpf(4)**(-t)
    return {0:3*(t-2)*mpf(4)**(-t),1:-k,t-1:mpf(1),t:k,t+1:mpf(-1)}
def CACB(t):
    a=lambda k: mpf(1)/3+mpf(2)/3*mpf(-0.5)**k
    return sum(a(k) for k in range(t-1)), sum(a(k+1) for k in range(t-1))
def per_root(t,eps,s,ep,zeta,lam,rho,Rt1,Rt,R1,d,r,invD,eta1,theta,KBc):
    Lw,Lm,U,om=r['Lw'],r['Lm'],r['U'],r['om']
    Xm=(6+lam) if SHARPEN else mpf('12.1'); X2=Xm**2
    xB=6*mpf(-0.5)**t; xN=6*mpf(-0.5)**(t-1); aB=mpf(1)/3+mpf(2)/3*mpf(-0.5)**t
    KB=Xm+abs(xB); KN=Xm+abs(xN)
    eP=invD+(ep+zeta)+om+U+(2.1*zeta+2*ep/((mpf('0.5')-eta1)*QCAP))+7*ep/((1-theta)*QCAP)+mpf('1.05')*zeta
    if SHARPEN:
        CA,CBc=CACB(t); exc=CA*Lw+CBc*(Lm+mpf('1.05')*zeta)
    else: exc=(t-1)*(Lw+Lm+mpf('1.05')*zeta)
    P=2*(exc+(t-1)*eP)+2*rho+Rt1+zeta+mpf('1.01')*invD+2*aB*Lw
    devN=3*rho+4*Rt1; devB=mpf('6.3')*rho+4*Rt
    M={}
    M[0]=(6+lam)**2
    M[1]=9*(1-zeta)-54*(ep+(t-1)*zeta)-18*rho-24*R1
    M[t-1]=xN**2+(X2-xN**2+KN**2)*(rho+zeta+d)+KN*(9*P+devN)
    if SHARPEN:
        lamB=om+KBc*ep+d                                   # 1 - W_in <= 1 - sum_B(m-d_y)/Δ^t
        M[t]=xB**2+(X2-xB**2)*(lamB+Lw+zeta)+KB*mpf('0.5')*(9*P+devB)   # cap-j/2 split: 1-W_cap <= lamB + Lw + zeta
        SN=1-om-KBc*ep
    else:
        lamB=om+Lw+Lm+zeta+2*t*eps+d
        M[t]=xB**2+(X2-xB**2)*lamB+KB*mpf('0.5')*(9*P+devB)+KB**2*Lw+mpf('13.4')*KB*zeta
        SN=(1-zeta)*(1-om-Lw-Lm)-d
    SB=1-2*eps-5*ep-2*U
    M[t+1]=mpf('0.5')*(xN**2*(SN-zeta)+xB**2*(SB-zeta))-xN**2*d-xN**2*Lm-abs(xN)*(9*P+devN)-abs(xB)*(9*P+devB)   # E934-11 gap 2: linearized (affine)
    return M,P,X2,Xm
def budget(t,eps,zstar,theta=mpf('0.2'),eta1=mpf('0.05'),verbose=False):
    eps=mpf(eps); zstar=mpf(zstar); invD=2*eps; n_lo=3-2*eps
    phi=(K3/zstar+KOUT_T*t)*eps/n_lo
    if phi>=mpf('0.5'): return mpf(10),dict(phi=False)
    lam,z0=lamC_of(t,eps,theta,eta1)
    zbar=(K3+KOUT_T*t*zstar)*eps/(n_lo*(1-phi))
    epbar=eps+zbar/theta; epc=eps+zstar/theta
    C=consts(t,theta,eta1,zstar,epc,eps)
    r=prim(t,eps,sqrt(epbar),epbar,zbar,lam,C,eta1); rc=prim(t,eps,sqrt(epc),epc,zstar,lam,C,eta1)
    dbar=(t-3)*(K3+KOUT_T*t)*eps/(n_lo*(1-phi))       # D-set root average (double counting)
    rho=r['rho']; extra=RHO_LOW*phi/(1-phi)
    Rt1=R1=rho+extra; Rt=mpf('3.1')*(rho+extra)
    global QCAP; QCAP=1-zstar
    M,P,X2,Xm=per_root(t,eps,sqrt(epbar),epbar,zbar,lam,rho,Rt1,Rt,R1,dbar,r,invD,eta1,theta,C['KB'])
    c=coeffs(t)
    main=sum(cj*M[j] for j,cj in c.items())
    low=X2*sum(cj for cj in c.values() if cj>0)
    rho_S=(1-phi)*rho+phi*RHO_LOW
    cD=(2**(t+3)+6)*mpf('1.01')*invD
    Gerr=sum(abs(cj) for cj in c.values())*(mpf('6.2')+Xm)*(cD+7*rho_S)
    total=(1-phi)*main+phi*low+Gerr
    side=dict(theta_ok=(1-theta)*(1-zstar)>=mpf('0.737'),zs=zstar<=mpf(1)/20,eta1_ok=eta1<=min(2*theta,mpf(1)/6),
              lam=lam<=mpf('0.1'),B21=rc['Lw']<=mpf('0.05'),
              bal=mpf('0.5')-eps-mpf('2.5')*epc-rc['U']-(mpf('0.5')+eta1)*rc['Lm']>=0,om1=rc['om']<=1,
              eps_small=eps<=mpf(1)/216000,main_neg=main<0,rho_ok=rho<=RHO_LOW,z0=z0<zstar,Dl=invD<=mpf(1)/324)
    if verbose:
        f=lambda x: float(x)
        print(f" t={t} eps=1e{f(log10(eps)):.2f} z*={f(zstar):.2e} phi={f(phi):.2e} lamC={f(lam):.2e} Lw={f(r['Lw']):.2e} rho={f(rho):.2e} d={f(dbar):.2e} P={f(P):.2e}")
        print("   M:",{j:round(f(v),5) for j,v in M.items()},f" main={f(main):.4e} low={f(phi*low):.2e} Gerr={f(Gerr):.3e} TOTAL={f(total):.4e} formal={f(-54*mpf(4)**-t+(432*(t-1)*mpf(4)**(-2*t) if t%2 else 0)):.4e}")
        print("   side",all(side.values()),{k:v for k,v in side.items() if not v})
    return total,side
def best(t,eps,**kw):
    b=None
    for k in range(40,300):
        z=mpf(10)**(-mpf(k)/20); tt,s=budget(t,eps,z,**kw)
        if all(s.values()) and (b is None or tt<b[0]): b=(tt,z)
    return b
def threshold(t,lo=-80,hi=-6,**kw):
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(36):
        mid=(lo+hi)/2; b=best(t,mpf(10)**mid,**kw)
        if b is not None and b[0]<0: lo=mid
        else: hi=mid
    return lo
if __name__=='__main__':
    import sys
    ts=[int(x) for x in sys.argv[1:]] or [4,5,6,7,8,10,12]
    for t in ts:
        print(f"formal t={t}:"); budget(t,mpf('1e-200'),mpf('1e-60'),verbose=True)
        l=threshold(t); c=int(floor(l)); b=best(t,mpf(10)**c)
        print(f"== t={t}: eps0 = 10^{float(l):.3f}; quoted 1e{c}: total {float(b[0]):.4e}"); budget(t,mpf(10)**c,b[1],verbose=True); sys.stdout.flush()
