# [VER934-3] independent general-t budget (formulas re-typed from my own re-derivation of T_GEN §1-§4).
from mpmath import mp, mpf, log10, power
mp.dps=80
def budget(le,alpha,t,c):  # c: dict degree->coef
    eps=mpf(10)**le; z=eps**alpha; ep=eps+mpf(1.5)*z**mpf(0.5); eta=ep**(mpf(1)/3); e0=eps**(mpf(1)/3); iD=2*eps
    lamC=6*e0+mpf(61.5)*e0+1000*t*eps+3*iD
    b0=44*eps/z+1000*t*eps
    om=15*eta; bm=mpf(1.2)*b0; bt=b0
    rho=lamC+56*eta+z+6*t*eps+bm+bt; R1=Rt1=rho; Rt=mpf(3.1)*rho
    d=mpf(1.2)*(t-1)*b0+(t-3)*z
    dt=power(1+2*eta+z,t-1)-1
    eP=iD+mpf(12.8)*ep+om+mpf(4.8)*eta+mpf(6.5)*z
    tauB=mpf(1)/3+mpf(2)/3*mpf(-0.5)**t
    P=2*(mpf(3.1)*dt+(t-1)*eP)+2*rho+Rt1+z+mpf(1.01)*iD+6*tauB*eta
    xN=6*mpf(-0.5)**(t-1); xB=6*mpf(-0.5)**t; KN=mpf(12.1)+abs(xN); KB=mpf(12.1)+abs(xB)
    B={}
    B[0]=(6+lamC)**2
    B[1]=9*(1-z-bm)-54*(ep+(t-1)*z)-18*rho-24*R1
    B[t-1]=xN**2+(mpf(146.41)-xN**2+KN**2)*(rho+z+d)+KN*(9*P+3*rho+4*Rt1)
    lamB=19*eta+z+8*ep+2*t*eps+mpf(0.6)*bt+d
    B[t]=xB**2+(mpf(146.41)-xB**2)*lamB+KB*(mpf(0.5)+eta)*(9*P+mpf(6.3)*rho+4*Rt)+mpf(13.4)*KB*z
    SN=1-19*eta-z-8*ep-2*t*eps-bm-mpf(0.6)*bt; SB=1-10*eta-2*eps-2*bt
    B[t+1]=(mpf(0.5)-eta)*(1-z)*(xN**2*SN+xB**2*SB)-xN**2*d-abs(xN)*(9*P+3*rho+4*Rt1)-abs(xB)*(mpf(0.5)+eta+z)*(9*P+mpf(6.3)*rho+4*Rt)
    for k,v in c.items():   # sign discipline: c_j>0 needs an upper bound, c_j<0 a lower bound (B[0],B[t-1],B[t] are upper; B[1],B[t+1] lower)
        if v!=0: assert (v>0)==(k in (0,t-1,t)), (k,v)
    cD=(power(2,t+3)+6)*mpf(1.01)*iD
    ErrG=sum(abs(v) for v in c.values())*mpf(18.3)*(cD+6*rho)
    tot=sum(c[k]*B[k] for k in c)+ErrG
    side=all([eps<=mpf(1)/60, z<=mpf(1)/20, eta<=mpf(1)/60, 3.5*ep+1.4*z<=0.2*eta, lamC<=mpf(0.1), b0<=mpf(0.5), iD<=mpf(1)/324])
    return tot, side
def formalV(t,c):
    S={j:36*mpf(4)**(-j) for j in range(t+1)}; S[t+1]=90*mpf(4)**(-t)
    return sum(c[k]*S[k] for k in c)
def thr(alpha,t,c):
    lo,hi=mpf(-400),mpf(-5)
    for _ in range(90):
        mid=(lo+hi)/2; T,s=budget(mid,alpha,t,c)
        if T<0 and s: lo=mid
        else: hi=mid
    return lo
def best(t,c,grid=None):
    grid=grid or [mpf(x)/1000 for x in range(780,900,5)]
    return max((thr(a,t,c),a) for a in grid)
from fractions import Fraction as Fr
LP={4:['31434173879/4238790000000','-1612860/38516947','0','102917111/99488893','-1'],
5:['183902368269/17432690000000','-5431790/95457291','27598063/27892304','5431790/95457291','-1'],
6:['364818014061/430140610000000','-311309/75414545','0','71260011/71027047','-1'],
7:['654870217163/602171630000000','-143061/27169456','60151682/60217163','143061/27169456','-1'],
8:['11025480683/154806830000000','-8179/24758970','0','68927370/68909507','-1'],
9:['508201349/5013490000000','-17680/38243151','50129823/50134900','17680/38243151','-1'],
10:['213809293/38092930000000','-217/8704827','0','39916589/39915814','-1'],
11:['7158403243/884032430000000','-3113/87502186','88402536/88403243','3113/87502186','-1'],
12:['669549773/995497730000000','-217/87633146','0','75118832/75118689','-1']}
def mpfr(s): f=Fr(s); return mpf(f.numerator)/f.denominator
if __name__=="__main__":
    print("t | test | formal V | best alpha | eps0 threshold | budget at quoted c_t")
    quoted={4:-39,5:-45,6:-48,7:-54,8:-57,9:-63,10:-66,11:-72,12:-75}
    for t in range(4,13):
        tests={}
        if t%2==0: tests["u^t(1-u)"]={t:mpf(1),t+1:mpf(-1)}
        else:
            k=12*(t-1)*mpf(4)**(-t); tests["h_t^o"]={0:3*(t-2)*mpf(4)**(-t),1:-k,t-1:mpf(1),t:k,t+1:mpf(-1)}
        c=LP[t]; tests["LP"]={0:mpfr(c[0]),1:mpfr(c[1]),t-1:mpfr(c[2]),t:mpfr(c[3]),t+1:mpfr(c[4])}
        for name,cc in tests.items():
            cc={k:v for k,v in cc.items() if v!=0}
            th,a=best(t,cc)
            q=quoted[t]; bq=min(budget(mpf(q),aa,t,cc)[0] for aa in [mpf(x)/1000 for x in range(780,900,5)])
            print(t,"|",name,"|",mp.nstr(formalV(t,cc),5),"|",mp.nstr(a,3),"| 10^",mp.nstr(th,5),"| at 1e%d:"%q,mp.nstr(bq,4),flush=True)
    # uniform claim c_t=10^-(4.4t+25), alpha=0.85, 4<=t<=200 (test: u^t(1-u) even, h_t^o odd)
    worst=None
    for t in range(4,201):
        if t%2==0: cc={t:mpf(1),t+1:mpf(-1)}
        else:
            k=12*(t-1)*mpf(4)**(-t); cc={0:3*(t-2)*mpf(4)**(-t),1:-k,t-1:mpf(1),t:k,t+1:mpf(-1)}
        T,s=budget(-(mpf('4.4')*t+25),mpf('0.85'),t,cc)
        nv=T*mpf(4)**t/54
        if worst is None or nv>worst[0]: worst=(nv,t,s)
        if not (T<0 and s): print("UNIFORM FAILS at t",t,mp.nstr(nv,4),s)
    print("uniform c_t=10^-(4.4t+25), alpha .85, t=4..200: worst normalised 4^t*budget/54 =",mp.nstr(worst[0],4),"at t",worst[1],"side",worst[2])
