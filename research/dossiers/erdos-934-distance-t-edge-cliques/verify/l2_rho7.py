# [VER934-5] independent budget for notes/L2.md (t=3, soft window). Fresh code from my own derivation (VERDICT5.md).
# Knobs: K3 = DS step-3 constant (Σ_{C0}(Δ-deg) <= K3 ε Δ^3), K5 = DS step-5 (|V(H)\C0| <= K5 ε Δ^2),
# tight=True uses my sharper constants (2ζ in ω̂, 3.3ζ+0.525ζ in u1); default = author's 2.11ζ, 3.9ζ.
from mpmath import mp, mpf, sqrt, log10
mp.dps=50
H=mpf(1)/2
def cst(th,e1,zc,epc,iD):
    q=1-zc
    Kwm=(16/q**2+2/q)/th
    eup=min(mpf(1),H+zc+2*iD+(8+Kwm)*epc)
    return dict(kL=sqrt(2*eup)/((H-e1)*q**2), kL2=1/(th*q**3*(H-e1))+2*e1/((H-e1)**2*q**2),
                KB=(16/q**3+2/q**2)/(H-e1), KU=2/(e1**2*q**2), eup=eup)
def per_root(eps,s,ep,z,lam,C,e1,tight):
    Lw=C['kL']*s+C['kL2']*ep; Lm=Lw+C['KB']*ep; U=C['KU']*ep
    om=2*eps+5*ep+2*U+(1+2*e1)*Lm+(2 if tight else mpf('2.11'))*z
    d2=z+om+Lw+Lm; d3=2*om+2*Lw
    return dict(Lw=Lw,Lm=Lm,U=U,om=om,rho=lam+d2+d3)
def lamC(eps,th,e1,K5,tight):
    iD=2*eps; z0=mpf('2.1')*eps
    C=cst(th,e1,z0,eps,iD); r=per_root(eps,sqrt(eps),eps,z0,0,C,e1,tight)
    side=dict(max_balpos=H-eps-mpf('2.5')*eps-r['U']-(H+e1)*r['Lm']>=0, max_om=r['om']+r['Lw']+r['Lm']<=1)
    return iD+2*r['Lw']+4*r['om']/(1-z0)+K5*eps, side
def Phi(eps,ep,z,rho,R1,R2,R3,r,lam,iD,tight):
    Lw,Lm,U,om=r['Lw'],r['Lm'],r['U'],r['om']
    u1=iD+ep+(mpf('3.825') if tight else mpf('3.9'))*z+om+Lw+Lm/2
    P=2*u1+mpf('1.5')*rho+R2+2*iD+Lw/2
    M0=(6+lam)**2
    M1=9-162*ep-mpf('246.6')*z-72*rho-24*R1
    M2=mpf('2.25')+mpf('14.5')*(9*P+3*rho+4*R2)+169*iD+338*(ep+mpf('1.1')*z)+169*rho
    M3=mpf('0.5625')*(1+Lw)+H*mpf('13.75')*(9*P+mpf('6.3')*rho+4*R3)+169*Lw+169*(om+mpf('1.1')*z)+169*(2*iD+3*ep+mpf('4.2')*z+2*rho)
    M4=H*mpf('2.25')*(1-2*z-om-Lw-Lm)+H*mpf('0.5625')*(1-z-2*eps-5*ep-2*U)-mpf('1.5')*(9*P+3*rho+4*R2)-mpf('0.75')*(9*P+mpf('6.3')*rho+4*R3)-mpf('2.25')*Lm
    return M0/16-M1/2+15*M2/16+M3/2-M4, (M0,M1,M2,M3,M4)
def total(eps,zs,th=mpf(1)/5,e1=mpf(1)/20,K3=mpf(44),K5=mpf(2000),tight=False,detail=False):
    eps,zs=mpf(eps),mpf(zs); iD=2*eps; nlo=3-2*eps
    phi=(K3/zs+K5)*eps/nlo
    if phi>=H: return None
    lam,sm=lamC(eps,th,e1,K5,tight)
    zb=(K3+K5*zs)*eps/(nlo*(1-phi)); epb=eps+zb/th; epc=eps+zs/th
    C=cst(th,e1,zs,epc,iD)
    r=per_root(eps,sqrt(epb),epb,zb,lam,C,e1,tight); rc=per_root(eps,sqrt(epc),epc,zs,lam,C,e1,tight)
    ex=mpf('3.1')*phi/(1-phi); R1=R2=r['rho']+ex; R3=mpf('3.1')*(r['rho']+ex)
    main,M=Phi(eps,epb,zb,r['rho'],R1,R2,R3,r,lam,iD,tight)
    rhoS=(1-phi)*r['rho']+phi*mpf('3.1')
    T=(1-phi)*main+phi*mpf('253.5')+3*(2913*iD+mpf('124.2')*7/6*rhoS)
    side=dict(theta=(1-th)*(1-zs)>=mpf('0.737'), zs=zs<=mpf(1)/20, eta1=e1<=min(2*th,mpf(1)/6),
              lam=lam<=mpf('0.1'), B21=rc['Lw']<=mpf('0.05'),
              balpos=H-eps-mpf('2.5')*epc-rc['U']-(H+e1)*rc['Lm']>=0, om=rc['om']+rc['Lw']+rc['Lm']<=1,
              eps=eps<=mpf(1)/216000, mainneg=main<0, rho31=r['rho']<=mpf('3.1'), z0=mpf('2.1')*eps<zs, **sm)
    if detail: return T,side,dict(phi=phi,zb=zb,epb=epb,s=sqrt(epb),lam=lam,Lw=r['Lw'],Lm=r['Lm'],U=r['U'],om=r['om'],rho=r['rho'],main=main,M=M,Lwcap=rc['Lw'])
    return T,side
def best(eps,**kw):
    b=None
    for k in range(40,400):               # zs = 10^(-k/40), fine grid
        zs=mpf(10)**(-mpf(k)/40); o=total(eps,zs,**kw)
        if o and all(o[1].values()) and (b is None or o[0]<b[0]): b=(o[0],zs)
    return b
def thresh(lo=-14,hi=-8,**kw):
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(36):
        mid=(lo+hi)/2; b=best(mpf(10)**mid,**kw)
        if b and b[0]<0: lo=mid
        else: hi=mid
    return lo
def breakeven(eps,key,lo,hi,**kw):
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(40):
        mid=(lo+hi)/2; b=best(eps,**{key:mid},**kw)
        if b and b[0]<0: lo=mid
        else: hi=mid
    return lo
if __name__=='__main__':
    import sys
    f=lambda x: mp.nstr(x,7)
    T,s=total(mpf('1e-90'),mpf('1e-40')); print("formal limit:",f(T),"(−81/64 =",f(mpf(-81)/64),")")
    e11=mpf('1e-11')
    for lab,kw in [("author consts K3=44",{}),("K3=20.01 (my DS-3)",dict(K3=mpf('20.01'))),("K3=37",dict(K3=mpf(37))),
                   ("K3=60.03 (3x mine)",dict(K3=mpf('60.03'))),("K3=132 (3x 44)",dict(K3=mpf(132))),("K5=6000",dict(K5=mpf(6000))),
                   ("tight consts",dict(tight=True)),("eta1=1/10",dict(e1=mpf(1)/10)),("eta1=1/6",dict(e1=mpf(1)/6)),
                   ("theta=1/10",dict(th=mpf(1)/10)),("theta=1/4",dict(th=mpf(1)/4))]:
        t=thresh(**kw); b=best(e11,**kw)
        print(f"{lab:24s} eps0=10^{float(t):.4f}  bound@1e-11={f(b[0]) if b else 'infeasible'}  zs={f(b[1]) if b else '-'}",flush=True)
    b=best(e11); T,s,d=total(e11,b[1],detail=True)
    print("detail @1e-11:",{k:(f(v) if not isinstance(v,tuple) else [f(x) for x in v]) for k,v in d.items()}); print(" side",s)
    for le in ('-11.1','-11.05'):
        b=best(mpf(10)**mpf(le),K3=mpf(132)); print(f" K3=132 at 10^{le}: bound {f(b[0])}")
    print("break-even K3 @1e-11:",f(breakeven(e11,'K3',10,400)))
    print("break-even K5 @1e-11:",f(breakeven(e11,'K5',100,10**7)))
    print("break-even K3 @1e-11 with K5=6000:",f(breakeven(e11,'K3',10,400,K5=mpf(6000))))
    # grid: negative on [1e-40,1e-11]?
    bad=[le for le in [-11-0.5*i for i in range(59)] if not (best(mpf(10)**le) and best(mpf(10)**le)[0]<0)]
    print("grid 10^-11..10^-40 (0.5 steps) failures:",bad)
