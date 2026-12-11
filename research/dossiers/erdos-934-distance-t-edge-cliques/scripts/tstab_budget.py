# Error budget for Theorem T (first-order stability of K4 on the core), t = 3.
# Every line mirrors a numbered inequality in T_STABILITY.md. Per-root bounds are LINEAR in the per-root error
# quantities (b1,b2,b3,rho,R1,R2,R3,P), so the root-average bound is obtained by inserting their averages.
from mpmath import mp, mpf, cbrt, sqrt, log10
mp.dps=30
def budget(eps, verbose=False):
    eps=mpf(eps); zeta=eps**(mpf(2)/3); epsp=eps+mpf('1.5')*sqrt(zeta); eta=cbrt(epsp)
    invD=2*eps                                  # DS step 1: Δ >= 1/(2ε)
    eta0=cbrt(eps); omega0=15*eta0; omega=15*eta # (2.1)
    lamC=6*eta0+mpf("4.1")*omega0+2000*eps+3*invD        # (2.4)
    beta0=44*eps/zeta+2000*eps                  # (2.5) |Bad|/Δ²
    b1=b2=mpf('1.2')*beta0; b3=beta0           # (2.6) root averages
    rho=lamC+50*eta+zeta+b2+b3                  # (2.3) average of rho(v)
    R1=R2=rho; R3=mpf('3.1')*rho                # (2.7)
    u1=mpf('3.6')*eta+mpf('5.4')*zeta+epsp+omega+invD          # (3.2)
    P=2*u1+mpf('1.5')*rho+R2+2*invD+mpf('1.5')*eta             # (3.3) Lemma P
    # per-j bounds (section 4)
    M0u=(6+lamC)**2
    M1l=9-162*epsp-mpf('246.6')*zeta-9*b1-72*rho-24*R1
    M2u=mpf('2.25')+mpf('14.5')*(9*P+3*rho+4*R2)+169*invD+338*(epsp+mpf('1.1')*zeta)+169*rho
    M3u=(mpf('0.5625')+3*eta)+(mpf('0.5')+eta)*mpf('13.75')*(9*P+mpf('6.3')*rho+4*R3) \
        +169*(omega+mpf('1.1')*zeta)+169*(2*invD+3*epsp+mpf('4.2')*zeta+2*rho)
    br_err=mpf('2.25')*(4*eta+zeta+omega+b2+b3/2)+mpf('0.5625')*(10*eta+2*b3)+3*(9*P+3*rho+4*R2)+mpf('1.5')*(9*P+mpf('6.3')*rho+4*R3)
    br=mpf('2.8125')-br_err
    assert br>0
    M4l=(mpf('0.5')-eta-zeta/2)*mpf('2.8125')-mpf('0.5')*br_err-169*(b1+b2)
    c=[mpf(1)/16,mpf(-1)/2,mpf(15)/16,mpf(1)/2,mpf(-1)]
    main=c[0]*M0u+c[1]*M1l+c[2]*M2u+c[3]*M3u+c[4]*M4l
    Gerr=sum(abs(x) for x in c)*(2913*invD+mpf("124.2")*7/6*rho)            # (1.4)
    total=main+Gerr
    if verbose:
        print(f"eps={float(eps):.3e} eta={float(eta):.3e} rho_bar={float(rho):.3e} P_bar={float(P):.3e}")
        print(f"  M0<={float(M0u):.5f} M1>={float(M1l):.5f} M2<={float(M2u):.5f} M3<={float(M3u):.5f} M4>={float(M4l):.5f}")
        print(f"  first-order part {float(main):.6f}  G-approx error {float(Gerr):.6f}  TOTAL 4096*avgK4/Δ^4 <= {float(total):.6f}")
    return total, dict(eta=eta,zeta=zeta,epsp=epsp,lamC=lamC,beta0=beta0)
print("Formal check at eps->0 should give -81/64 =",-81/64)
budget(mpf('1e-80'),True)
# find eps0: largest eps with total<0 (bisection in log10)
lo,hi=mpf(-120),mpf(-1)
for _ in range(200):
    mid=(lo+hi)/2
    try: ok=budget(mpf(10)**mid)[0]<0
    except AssertionError: ok=False
    if ok: lo=mid
    else: hi=mid
eps0=mpf(10)**lo
print("eps0 = 10^%.4f"%float(lo)); t,d=budget(eps0*mpf('0.999'),True)
print("side conditions: eps<=1/60:",eps0<=mpf(1)/60," zeta<=1/20:",d['zeta']<=mpf(1)/20," eta<=1/10:",d['eta']<=mpf('0.1'),
      " 3.5eps'+1.4zeta<=0.2eta:",3.5*d['epsp']+1.4*d['zeta']<=0.2*d['eta'],
      " eta<=1/60 (E934-5):",d['eta']<=mpf(1)/60," lamC<=0.1 (|C|<=3.1Δ²):",d['lamC']<=mpf('0.1')," 2eps+beta0<=2 (|C|>=Δ²):",2*eps0+d['beta0']<=2)
