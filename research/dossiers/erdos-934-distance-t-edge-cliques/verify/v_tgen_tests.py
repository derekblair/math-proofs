# [VER934-3] exact nonnegativity certificates for the t>=4 tests (new code).
import sympy as sp
from fractions import Fraction as Fr
u=sp.symbols('u')
def cert(coefs_by_deg, name):
    h=sum(sp.Rational(c)*u**d for d,c in coefs_by_deg.items())
    P=sp.Poly(h,u)
    nroots=P.count_roots(-1,1)   # real roots in [-1,1] counted with multiplicity
    sq=sp.sqf_part(P)
    # sign at a sample point and endpoints
    vals=[h.subs(u,x) for x in (-1,sp.Rational(-1,2),0,sp.Rational(1,4),sp.Rational(1,2),1)]
    ok=(sq.count_roots(-1,1)==0 and h.subs(u,0)>0) or None
    # if roots exist (e.g. double root at 1/4 or at ±1), check h>=0 by sign between consecutive distinct roots
    rts=[] if nroots==0 else sorted(set([r for r in sp.real_roots(P) if -1<=r<=1]),key=lambda r: float(r))
    pts=[-1]+rts+[1]; minsign=True
    for a,b in zip(pts[:-1],pts[1:]):
        m=(sp.nsimplify(a)+sp.nsimplify(b))/2 if not isinstance(a,sp.CRootOf) else None
        mid=sp.Rational(sp.N((sp.N(a,50)+sp.N(b,50))/2,50))
        if h.subs(u,mid)<0: minsign=False
    for r in rts:
        if sp.N(h.subs(u,r),60)< -1e-50: minsign=False
    return dict(name=name,roots_in_I=nroots,distinct=[sp.N(r,8) for r in rts],nonneg=minsign,h1_4=sp.N(h.subs(u,sp.Rational(1,4)),6))
out=[]
for t in range(5,42,2):
    k=Fr(12*(t-1),4**t)
    co={0:Fr(3*(t-2),4**t),1:-k,t-1:Fr(1),t:k,t+1:Fr(-1)}
    r=cert(co,f"h_{t}^o"); out.append(r); print(r,flush=True)
# analytic condition 6(t-1)^2 <= 2^t
print("6(t-1)^2<=2^t holds for odd t in 9..199:",all(6*(t-1)**2<=2**t for t in range(9,200,2)),"; fails at t=7:",6*36<=128)
LP={4:['31434173879/4238790000000','-1612860/38516947','0','102917111/99488893','-1'],
5:['183902368269/17432690000000','-5431790/95457291','27598063/27892304','5431790/95457291','-1'],
6:['364818014061/430140610000000','-311309/75414545','0','71260011/71027047','-1'],
7:['654870217163/602171630000000','-143061/27169456','60151682/60217163','143061/27169456','-1'],
8:['11025480683/154806830000000','-8179/24758970','0','68927370/68909507','-1'],
9:['508201349/5013490000000','-17680/38243151','50129823/50134900','17680/38243151','-1'],
10:['213809293/38092930000000','-217/8704827','0','39916589/39915814','-1'],
11:['7158403243/884032430000000','-3113/87502186','88402536/88403243','3113/87502186','-1'],
12:['669549773/995497730000000','-217/87633146','0','75118832/75118689','-1']}
for t,c in LP.items():
    co={0:Fr(c[0]),1:Fr(c[1]),t-1:Fr(c[2]),t:Fr(c[3]),t+1:Fr(c[4])}
    r=cert(co,f"LP_t{t}"); 
    signs=(co[0]>=0, co[1]<=0, co[t-1]>=0, co[t]>=0, co[t+1]<0)
    print(r,"signs ok:",all(signs),flush=True)
for t in range(4,13,2):
    print(cert({t:Fr(1),t+1:Fr(-1)},f"u^{t}(1-u)"))
