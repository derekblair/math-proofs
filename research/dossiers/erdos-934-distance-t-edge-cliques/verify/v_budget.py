# [VER934] independent evaluation of the final algebra of T_STABILITY (formulas re-typed from my own re-derivation).
from mpmath import mp, mpf, log10
mp.dps=40
def total(le, cons=1):
    eps=mpf(10)**le; zeta=eps**(mpf(2)/3); ep=eps+mpf(1.5)*zeta**mpf(0.5); eta=ep**(mpf(1)/3); iD=2*eps  # 1/Δ <= 2ε (DS step 1)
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
    # M4: I use weight bound (1/2+eta) instead of 1/2 on the subtracted terms (my re-derivation: L' <= (1/2-eta)jΔ <= Δ^2/2 suffices; keep conservative)
    M4=(mpf(0.5)-eta-zeta/2)*mpf(2.8125)-(mpf(0.5)+eta)*(mpf(2.25)*(19*eta+zeta+b2+b3/2)+mpf(0.5625)*(10*eta+2*b3)+3*(9*P+3*rho+4*R2)+mpf(1.5)*(9*P+mpf(6.3)*rho+4*R3))-169*(b1+b2)
    approx=3*(2913*iD+mpf(124.2)*rho)
    T=M0/16-M1/2+15*M2/16+M3/2-M4+approx
    side=dict(eps=eps<=mpf(1)/60,zeta=zeta<=mpf(1)/20,eta=eta<=mpf(1)/60,sc=3.5*ep+1.4*zeta<=0.2*eta,lamC=lamC<=0.1)
    return T,eta,rho,side
for le in [-80,-60,-50,-45,-44,-43.55,-43.5,-43]:
    T,eta,rho,s=total(le); print(le, "bound=",mp.nstr(T,8),"eta",mp.nstr(eta,4),"rho",mp.nstr(rho,4),all(s.values()))
lo,hi=mpf(-80),mpf(-30)
for _ in range(80):
    mid=(lo+hi)/2
    if total(mid)[0]<0: lo=mid
    else: hi=mid
print("threshold log10(eps0) =",mp.nstr(lo,6))
# sensitivity: inherited hand constants x10
lo2,hi2=mpf(-80),mpf(-30)
for _ in range(80):
    mid=(lo2+hi2)/2
    if total(mid,cons=10)[0]<0: lo2=mid
    else: hi2=mid
print("threshold with DS constants x10:",mp.nstr(lo2,6))
