# Feasibility probe (NOT a proof): how c_3 would scale if the stability chain had better exponents.
# Same t=3 budget formulas/coefficients as tstab_budget.py (T_STABILITY), with the parameter chain overridden.
from mpmath import mp, mpf, cbrt, sqrt, log10
mp.dps=60
def budget3(eps, eta_of, epsp_of, zeta_of, beta_of, eta0_of=cbrt):
    eps=mpf(eps); zeta=zeta_of(eps); epsp=epsp_of(eps,zeta); eta=eta_of(epsp)
    invD=2*eps; eta0=eta0_of(eps); omega0=15*eta0; omega=15*eta
    lamC=6*eta0+mpf("4.1")*omega0+2000*eps+3*invD
    beta0=beta_of(eps,zeta)
    b1=b2=mpf('1.2')*beta0; b3=beta0
    rho=lamC+50*eta+zeta+b2+b3; R1=R2=rho; R3=mpf('3.1')*rho
    u1=mpf('3.6')*eta+mpf('5.4')*zeta+epsp+omega+invD
    P=2*u1+mpf('1.5')*rho+R2+2*invD+mpf('1.5')*eta
    M0u=(6+lamC)**2
    M1l=9-162*epsp-mpf('246.6')*zeta-9*b1-72*rho-24*R1
    M2u=mpf('2.25')+mpf('14.5')*(9*P+3*rho+4*R2)+169*invD+338*(epsp+mpf('1.1')*zeta)+169*rho
    M3u=(mpf('0.5625')+3*eta)+(mpf('0.5')+eta)*mpf('13.75')*(9*P+mpf('6.3')*rho+4*R3)+169*(omega+mpf('1.1')*zeta)+169*(2*invD+3*epsp+mpf('4.2')*zeta+2*rho)
    br_err=mpf('2.25')*(4*eta+zeta+omega+b2+b3/2)+mpf('0.5625')*(10*eta+2*b3)+3*(9*P+3*rho+4*R2)+mpf('1.5')*(9*P+mpf('6.3')*rho+4*R3)
    if br_err>=mpf('2.8125') or eta>mpf(1)/60: return mpf(1)
    M4l=(mpf('0.5')-eta-zeta/2)*mpf('2.8125')-mpf('0.5')*br_err-169*(b1+b2)
    c=[mpf(1)/16,mpf(-1)/2,mpf(15)/16,mpf(1)/2,mpf(-1)]
    main=c[0]*M0u+c[1]*M1l+c[2]*M2u+c[3]*M3u+c[4]*M4l
    return main+3*(2913*invD+mpf("124.2")*rho)
def eps0(**kw):
    lo,hi=mpf(-200),mpf(-0.5)
    for _ in range(90):
        mid=(lo+hi)/2
        if budget3(mpf(10)**mid,**kw)<0: lo=mid
        else: hi=mid
    return float(lo)
A=mpf('0.8325')
S={
 'S0 current: zeta=eps^0.8325, eps\'=eps+1.5sqrt(zeta), eta=eps\'^(1/3), beta0=44eps/zeta':
   dict(eta_of=cbrt, epsp_of=lambda e,z: e+mpf('1.5')*sqrt(z), zeta_of=lambda e: e**A, beta_of=lambda e,z: 44*e/z+2000*e),
 'S1 L2 balance only: eta=eps\'^(1/2) (globalisation unchanged)':
   dict(eta_of=sqrt, epsp_of=lambda e,z: e+mpf('1.5')*sqrt(z), zeta_of=lambda e: e**A, beta_of=lambda e,z: 44*e/z+2000*e),
 'S2 no core/globalisation loss: zeta=0, beta0=0, eps\'=10eps, eta=eps\'^(1/3)':
   dict(eta_of=cbrt, epsp_of=lambda e,z: 10*e, zeta_of=lambda e: mpf(0), beta_of=lambda e,z: mpf(0)),
 'S3 both: eps\'=10eps, eta=eps\'^(1/2)':
   dict(eta_of=sqrt, epsp_of=lambda e,z: 10*e, zeta_of=lambda e: mpf(0), beta_of=lambda e,z: mpf(0)),
 'S4 fully linear: eta=eps\'=10eps':
   dict(eta_of=lambda x: x, epsp_of=lambda e,z: 10*e, zeta_of=lambda e: mpf(0), beta_of=lambda e,z: mpf(0)),
 'S5 fully linear, eta=100eps':
   dict(eta_of=lambda x: 10*x, epsp_of=lambda e,z: 10*e, zeta_of=lambda e: mpf(0), beta_of=lambda e,z: mpf(0)),
}

for k in list(S):
    v=dict(S[k]); print(f"{k}:  10^{eps0(**v):.2f}")
lin=lambda x: 10*x
for name,eo in [('eta0=eps^(1/2)',sqrt),('eta0=10eps',lin)]:
    for k in ['S3 both: eps\'=10eps, eta=eps\'^(1/2)','S4 fully linear: eta=eps\'=10eps','S5 fully linear, eta=100eps']:
        v=dict(S[k]); v['eta0_of']=eo; print(f"{k} + {name}:  10^{eps0(**v):.2f}")
