# Girth-7 regular, version b (my own). Corrections are charged additively:
#   X(v) = 2e*(1/5)*MP^2 + 2(MP+MQ)*(4e + e(e-1)) + 2K(e),
# where MP and MQ are maxima over ALL profiles at this k, and the 4/5 row factor is kept for e = 0.
from reg7_try import profiles, K
from fractions import Fraction as F
from collections import Counter
def margin(p,lam,MP,MQ):
    e,n1,n2,n3,n4,n5,n6,T=[p[x] for x in ('e','n1','n2','n3','n4','n5','n6','T')]
    D=T//3
    Pmax=n4+2*n5+3*n6; Psum=4*n4+10*n5+18*n6; Qmax=2*n1+n2; Qsum=2*n1+2*n2
    raw=F(4,5)*Pmax*Psum if Qsum==0 else F(Pmax*Psum+Qmax*Qsum)
    xb=F(Psum+Qsum,6); pop=6*(xb*xb+F((D+e+n1+n5)**2,4))
    X=2*e*F(1,5)*MP*MP+2*(MP+MQ)*(4*e+e*(e-1))+2*K(e)
    rhs=8*(F(15*n3,2)-F(n3*n3,40)-F(13*T,2))
    S=n2+n4
    return (1+1/lam)*(min(raw,pop)+X)+(1+lam)*F(6*S*S,5)-rhs
if __name__=="__main__":
    for k in (2,3,4):
        P=profiles(k); MP=max(p['n4']+2*p['n5']+3*p['n6'] for p in P); MQ=max(2*p['n1']+p['n2'] for p in P)
        best=None
        for lam in [F(1),F(5,4),F(3,2),F(8,5),F(2),F(5,2),F(3)]:
            s=[p for p in P if margin(p,lam,MP,MQ)>=0]
            if best is None or len(s)<len(best[0]): best=(s,lam)
        s,lam=best
        print("k",k,"MP",MP,"MQ",MQ,"profiles",len(P),"survivors",len(s),"lam",lam,Counter(p['e'] for p in s))
