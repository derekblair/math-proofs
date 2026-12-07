# Round 19 (my own): per-vertex Minkowski test for 6-regular H = G of girth 7.
# At each root v, D = M + eps, where M is the u_i-frame main term and eps the lateral correction (both local to v).
# Hence ||P0 sym M|| >= ||E_good|| - ||E_bad|| - N(eps), and sum_v ||P0 sym M||^2 <= sum_u U(u).
# So it suffices that, for every profile, U(profile) < g(profile) := (sqrt LB - sqrt Fb - Neps)_+^2.
# All square roots are bounded rigorously: lower bounds use floor isqrt at scale 10^6, upper bounds use ceil.
from fractions import Fraction as F
from math import isqrt
from reg7_try import profiles
SC=10**6
def sqrt_lo(x):  # a rational <= sqrt(x)
    x=F(x); 
    if x<=0: return F(0)
    return F(isqrt(x.numerator*SC*SC//x.denominator),SC)
def sqrt_hi(x):
    x=F(x)
    if x<=0: return F(0)
    r=isqrt(-(-x.numerator*SC*SC//x.denominator)); 
    return F(r+1,SC)
def U(p):
    e,n1,n2,n3,n4,n5,n6,T=[p[x] for x in ('e','n1','n2','n3','n4','n5','n6','T')]
    D=T//3
    Pmax=n4+2*n5+3*n6; Psum=4*n4+10*n5+18*n6; Qmax=2*n1+n2; Qsum=2*n1+2*n2
    raw=F(Pmax*Psum+Qmax*Qsum)
    xb=F(Psum+Qsum,6); pop=6*(xb*xb+F((D+e+n1+n5)**2,4))
    return min(raw,pop)
def LB(p):
    n3,T=p['n3'],p['T']; return 8*(F(15*n3,2)-F(n3*n3,40)-F(13*T,2))
def Neps_hi(e, table=None):
    if table is not None: return table[e]
    return sqrt_hi(8*e*e)+e*(e-1)
def test(p,Fb,Ne):
    lo=sqrt_lo(LB(p))-sqrt_hi(Fb)-Ne
    if lo<=0: return False
    return U(p) < lo*lo
if __name__=="__main__":
    import sys
    from collections import Counter
    for k in (2,3,4):
        P=profiles(k)
        surv=[p for p in P if not test(p,F(6*(p['n2']+p['n4'])**2,5),Neps_hi(p['e']))]
        print("k",k,"profiles",len(P),"crude-Minkowski survivors",len(surv),Counter(p['e'] for p in surv))
