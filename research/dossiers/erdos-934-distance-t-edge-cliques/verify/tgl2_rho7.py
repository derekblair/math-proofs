# [VER934-6] independent budget for notes/TGEN_L2.md (t>=4). Fresh code from my own derivation (VERDICT6.md).
# K3: DS-3 (Σ_{C0}(Δ-deg) <= K3 εΔ^t); K5: DS-5 (|V(H)\C0| <= K5 t ε Δ^{t-1}). sharp=True: E934-10 sharpenings.
from mpmath import mp, mpf, sqrt, log10, floor
mp.dps=330
H=mpf(1)/2; TH=mpf(1)/5; E1=mpf(1)/20
def a_(h): return mpf(1)/3+mpf(2)/3*(-H)**h
def coef(t):
    if t%2==0: return {t:mpf(1),t+1:mpf(-1)}
    k=12*(t-1)*mpf(4)**(-t); return {0:3*(t-2)*mpf(4)**(-t),1:-k,t-1:mpf(1),t:k,t+1:mpf(-1)}
def cst(t,zc,epc,eps):
    q=1-zc; Kwm=(16/q**2+2/q)/TH
    eup=min(mpf(1),H+zc+2*t*eps+(8+Kwm)*epc)
    return dict(q=q,kL=sqrt(2*eup)/((H-E1)*q**2),kL2=1/(TH*q**3*(H-E1))+2*E1/((H-E1)**2*q**2),
                KBd=(16/q**3+2/q**2)/(H-E1),KU=2/(E1**2*q**2))
def soft(t,eps,s,ep,z,C,sharp):
    Lw=C['kL']*s+C['kL2']*ep; Lm=Lw+C['KBd']*ep; U=C['KU']*ep
    om=2*eps+5*ep+2*U+(1+2*E1)*Lm+mpf('2.11')*z+2*t*eps
    d2=om+C['KBd']*ep if sharp else z+om+Lw+Lm+2*t*eps
    return dict(Lw=Lw,Lm=Lm,U=U,om=om,d2=d2,d3=2*om+2*Lw)
def total(t,eps,zs,K3=mpf(44),K5=mpf(1000),sharp=True,detail=False):
    eps=mpf(eps); zs=mpf(zs); iD=2*eps; nlo=3-2*eps
    phi=(K3/zs+K5*t)*eps/nlo
    if phi>=H: return None
    z0=mpf('1.01')*2*eps/(1-2*eps)**(t-1)
    C0=cst(t,z0,eps,eps); r0=soft(t,eps,sqrt(eps),eps,z0,C0,sharp)
    lam=2*iD+2*r0['Lw']+4*r0['om']/(1-z0)+K5*t*eps
    zb=(K3+K5*t*zs)*eps/(nlo*(1-phi)); epb=eps+zb/TH; epc=eps+zs/TH
    C=cst(t,zs,epc,eps); r=soft(t,eps,sqrt(epb),epb,zb,C,sharp); rc=soft(t,eps,sqrt(epc),epc,zs,C,sharp)
    db=(t-3)*(K3+K5*t)*eps/(nlo*(1-phi))
    rho=lam+r['d2']+r['d3']; ex=mpf('3.1')*phi/(1-phi); R1=Rn=rho+ex; Rb=mpf('3.1')*(rho+ex)
    Lw,Lm,U,om,q=r['Lw'],r['Lm'],r['U'],r['om'],C['q']; z=zb; ep=epb
    Xm=6+lam if sharp else mpf('12.1'); X2=Xm**2
    xN=6*(-H)**(t-1); xB=6*(-H)**t; tB=a_(t); KN=Xm+abs(xN); KBs=Xm+abs(xB)
    eP=iD+(ep+z)+om+U+mpf('2.1')*z+2*ep/((H-E1)*q)+7*ep/((1-TH)*q)+mpf('1.05')*z
    CA=sum(a_(k) for k in range(t-1)); CB=sum(a_(k+1) for k in range(t-1))
    exc=CA*Lw+CB*(Lm+mpf('1.05')*z) if sharp else (t-1)*(Lw+Lm+mpf('1.05')*z)
    P=2*(exc+(t-1)*eP)+2*rho+Rn+z+mpf('1.01')*iD+2*tB*Lw
    dN=3*rho+4*Rn; dB=mpf('6.3')*rho+4*Rb
    M={0:(6+lam)**2, 1:9*(1-z)-54*(ep+(t-1)*z)-18*rho-24*R1,
       t-1:xN**2+(X2-xN**2+KN**2)*(rho+z+db)+KN*(9*P+dN)}
    if sharp:
        lB=om+C['KBd']*ep+db; M[t]=xB**2+(X2-xB**2)*(lB+Lw+z)+H*KBs*(9*P+dB); SN=1-om-C['KBd']*ep
    else:
        lB=om+Lw+Lm+z+2*t*eps+db; M[t]=xB**2+(X2-xB**2)*lB+H*KBs*(9*P+dB)+KBs**2*Lw+mpf('13.4')*KBs*z; SN=(1-z)*(1-om-Lw-Lm)-db
    SB=1-2*eps-5*ep-2*U
    M[t+1]=H*(xN**2*(SN-z)+xB**2*(SB-z))-xN**2*(db+Lm)-abs(xN)*(9*P+dN)-abs(xB)*(9*P+dB)
    c=coef(t); main=sum(cj*M[j] for j,cj in c.items()); low=X2*sum(v for v in c.values() if v>0)
    rS=(1-phi)*rho+phi*mpf('3.1')
    G=sum(abs(v) for v in c.values())*(mpf('6.2')+Xm)*((2**(t+3)+6)*mpf('1.01')*iD+7*rS)
    T=(1-phi)*main+phi*low+G
    side=dict(th=(1-TH)*(1-zs)>=mpf('0.737'),zs=zs<=mpf(1)/20,lam=lam<=mpf('0.1'),B21=rc['Lw']<=mpf('0.05'),
        balc=H-eps-mpf('2.5')*epc-rc['U']-(H+E1)*rc['Lm']>=0, cov=rc['om']+C['KBd']*epc+rc['Lw']+rc['Lm']<=1,
        bal0=H-mpf('3.5')*eps-r0['U']-(H+E1)*r0['Lm']>=0, cov0=r0['om']+r0['Lw']+r0['Lm']+C0['KBd']*eps<=1,
        eps=eps<=mpf(1)/216000, mainneg=main<0, rho=rho<=mpf('3.1'), z0=z0<zs, SNle1=SN<=1, D=iD<=mpf(1)/324)
    if detail: return T,side,dict(phi=phi,lam=lam,Lw=Lw,rho=rho,d=db,P=P,main=main,G=G)
    return T,side
def best(t,eps,kmax=600,**kw):
    b=None
    for k in range(20,kmax,2):
        zs=mpf(10)**(-mpf(k)/40); o=total(t,eps,zs,**kw)
        if o and all(o[1].values()) and (b is None or o[0]<b[0]): b=(o[0],zs)
    return b
def thresh(t,**kw):
    lo,hi=mpf(-1.5*t-20),mpf(-6)
    for _ in range(30):
        mid=(lo+hi)/2; b=best(t,mpf(10)**mid,**kw)
        if b and b[0]<0: lo=mid
        else: hi=mid
    return lo
def breakK3(t,eps):
    lo,hi=mpf(10),mpf(2000)
    for _ in range(30):
        mid=(lo+hi)/2; b=best(t,eps,K3=mid)
        if b and b[0]<0: lo=mid
        else: hi=mid
    return lo
