# [VER934-2] my own budget (same formulas as v_budget.py) with zeta = eps^alpha; extra side conditions; DS-constant sensitivity.
from mpmath import mp, mpf
mp.dps=40
def total(le, alpha, cons=1, m4w=True):
    eps=mpf(10)**le; zeta=eps**alpha; ep=eps+mpf(1.5)*zeta**mpf(0.5); eta=ep**(mpf(1)/3); iD=2*eps
    e3=eps**(mpf(1)/3)
    lamC=6*e3+mpf(4.1)*15*e3+2000*eps*cons+3*iD
    beta0=44*eps/zeta*cons+2000*eps*cons
    om=15*eta; b1=b2=mpf(1.2)*beta0; b3=beta0
    rho=lamC+50*eta+zeta+b2+b3; R1=R2=rho; R3=mpf(3.1)*rho
    u1=mpf(3.6)*eta+mpf(5.4)*zeta+ep+om+iD
    P=2*u1+mpf(1.5)*rho+R2+2*iD+mpf(1.5)*eta
    M0=(6+lamC)**2
    M1=9-162*ep-mpf(246.6)*zeta-9*b1-72*rho-24*R1
    M2=mpf(2.25)+mpf(14.5)*(9*P+3*rho+4*R2)+169*iD+338*(ep+mpf(1.1)*zeta)+169*rho
    M3=mpf(0.5625)+3*eta+(mpf(0.5)+eta)*mpf(13.75)*(9*P+mpf(6.3)*rho+4*R3)+169*(om+mpf(1.1)*zeta)+169*(2*iD+3*ep+mpf(4.2)*zeta+2*rho)
    w4=(mpf(0.5)+eta) if m4w else mpf(0.5)
    M4=(mpf(0.5)-eta-zeta/2)*mpf(2.8125)-w4*(mpf(2.25)*(19*eta+zeta+b2+b3/2)+mpf(0.5625)*(10*eta+2*b3)+3*(9*P+3*rho+4*R2)+mpf(1.5)*(9*P+mpf(6.3)*rho+4*R3))-169*(b1+b2)
    approx=3*(2913*iD+mpf(124.2)*rho)
    T=M0/16-M1/2+15*M2/16+M3/2-M4+approx
    side=dict(eps_le_1_60=eps<=mpf(1)/60, zeta_le_1_20=zeta<=mpf(1)/20, eta_le_1_60=eta<=mpf(1)/60,
              sc=3.5*ep+1.4*zeta<=0.2*eta, lamC_le_0_1=lamC<=0.1, Cge=2*eps+beta0<=2,
              thetaG=(1-zeta**mpf(0.5))*(1-zeta)>=mpf('0.737'), rho_small=rho<=mpf('0.01'))
    return T,dict(eta=eta,zeta=zeta,ep=ep,beta0=beta0,rho=rho),side
def thr(alpha,cons=1,m4w=True):
    lo,hi=mpf(-120),mpf(-5)
    for _ in range(90):
        mid=(lo+hi)/2; T,_,s=total(mid,alpha,cons,m4w)
        if T<0 and all(s.values()): lo=mid
        else: hi=mid
    return lo
if __name__=="__main__":
    for a in [mpf(2)/3, mpf('0.80'), mpf('0.82'), mpf('0.832'), mpf('0.84'), mpf('0.86')]:
        print("alpha",mp.nstr(a,4),"eps0=10^",mp.nstr(thr(a),6),"(author M4 weight 1/2:",mp.nstr(thr(a,m4w=False),6),")")
    a=mpf('0.832')
    for le in [-37,-36,-35.5]:
        T,q,s=total(le,a); print(" alpha .832 eps=1e%s"%le,"bound",mp.nstr(T,6),{k:mp.nstr(v,3) for k,v in q.items()},"all side ok:",all(s.values()),[k for k,v in s.items() if not v])
    # monotonicity on [1e-80,1e-36]: bound negative for every eps <= 1e-36 ?
    bad=[le for le in [ -36-0.25*i for i in range(180)] if total(le,a)[0]>=0]
    print(" any eps in [1e-81,1e-36] with bound>=0:",bad[:5])
    for cons in [3,10,100]:
        print(" DS/beta0 constants x",cons,": eps0=10^",mp.nstr(thr(a,cons),6),"; bound at 1e-36:",mp.nstr(total(-36,a,cons)[0],5))
    # best alpha with DS x10
    best=max(((thr(mpf(x)/1000,10),x) for x in range(780,880,4)))
    print(" with DS x10, best alpha",best[1]/1000,"eps0=10^",mp.nstr(best[0],6))
