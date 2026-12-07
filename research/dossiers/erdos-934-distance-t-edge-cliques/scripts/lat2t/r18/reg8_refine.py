# My own refinement for the crude survivors of reg8_mine.py, using my own balance + Mantel-lite cap on c_Q.
# Cap (see notes/REG8_18.md): c_Q <= floor(4D/3 + (2 n4 + n2)/3 + n5/3 + 2 n1/3 + e25/2).
from reg8_mine import *
import math
def cap(p):
    D=p['T']//3
    x=F(4*D,3)+F(2*p['n4']+p['n2'],3)+F(p['n5'],3)+F(2*p['n1'],3)+F(p['e25'],2)
    return x.numerator//x.denominator
def ebad_bound(p):
    S=p['n2']+p['n4']; c=min(cap(p),S)
    if S==0: return F(0)
    if c<=0: return F(0)
    q,r=divmod(S,c); sc2=q*c*c+r*r
    return min(F(6*S*S,5), 2*sc2-F(2*S*S,15))
def margin(p,lam):
    n1,n2,n3,n4,n5,n6,T=[p[x] for x in ('n1','n2','n3','n4','n5','n6','T')]
    D=T//3
    Pmax=n4+2*n5+3*n6; Psum=4*n4+10*n5+18*n6; Qmax=2*n1+n2; Qsum=2*n1+2*n2
    raw=F(4,5)*Pmax*Psum if Qsum==0 else F(Pmax*Psum+Qmax*Qsum)
    xb=F(Psum+Qsum,6); pop=6*(xb*xb+F((D+n1+n5)**2,4))
    Eall=min(raw,pop)
    rhs=8*(F(15*n3,2)-F(n3*n3,40)-F(13*T,2))
    return (1+1/lam)*Eall+(1+lam)*ebad_bound(p)-rhs
if __name__=="__main__":
    lams={0:F(1),1:F(1),2:F(1),3:F(3,2),4:F(8,5)}
    for k in range(5):
        P=profiles(k); worst=max(margin(p,lams[k]) for p in P)
        surv=[p for p in P if margin(p,lams[k])>=0]
        print("k",k,"profiles",len(P),"survivors",len(surv),"worst margin",float(worst))
        for p in surv[:5]: print("  ",p,float(margin(p,lams[k])),cap(p))
