# My own re-enumeration of R8.4 (6-regular H = G, girth >= 8, t = 4, Delta = 6), written from my own derivation.
# Class equations: V_r = {x in N_4(v): k(x) = m(x) = r}, q(x) = 6 - r; R_4 is empty.
from fractions import Fraction as F
import itertools, sys
def profiles(k):
    d=3*k; out=[]
    for n6 in range(0,k+1):
     for n5 in range(0,8):
      for n4 in range(0,2*d+1):
        base=F(n4,2)+F(8*n5,5)+3*n6
        if base>d: continue
        r12=n4+2*n5+3*n6-d          # = 2 n1 + n2
        if r12<0: continue
        for n1 in range(0,r12//2+1):
          n2=r12-2*n1; n3=250-k-(n1+n2+n4+n5+n6)
          if n3<0: continue
          assert n1+2*n2+3*n3+4*n4+5*n5+6*n6==750
          e15=5*n1
          # e25,e35,e45,e55 from the class-5 equation; e24 = 4 n2 - e25; class 4 gives e34 + 2 e44 = 2 n4 - e24 - e45
          for e55 in range(0,n5//2+1):
           for e45 in range(0,n5+1):
            for e35 in range(0,n5+1):
              e25=n5-e15-e35-e45-2*e55
              if e25<0 or e25>4*n2: continue
              e24=4*n2-e25
              rem=2*n4-e24-e45
              if rem<0: continue
              for e44 in range(0,rem//2+1):
                e34=rem-2*e44
                T=e34+e35
                if T>3*n3 or (3*n3-T)%2: continue
                SF2=F(3,20)*e25+F(1,4)*e34+F(2,5)*e35+F(1,2)*e44+F(13,20)*e45+F(4,5)*e55
                if base+SF2!=d: continue
                out.append(dict(n1=n1,n2=n2,n3=n3,n4=n4,n5=n5,n6=n6,e25=e25,e34=e34,e35=e35,e44=e44,e45=e45,e55=e55,T=T))
    return out
def brackets(p,lam):
    n1,n2,n3,n4,n5,n6,T=[p[x] for x in ('n1','n2','n3','n4','n5','n6','T')]
    D=T//3
    Pmax=n4+2*n5+3*n6; Psum=4*n4+10*n5+18*n6; Qmax=2*n1+n2; Qsum=2*n1+2*n2
    raw=F(4,5)*Pmax*Psum if Qsum==0 else F(Pmax*Psum+Qmax*Qsum)
    xb=F(Psum+Qsum,6); pop=6*(xb*xb+F((D+n1+n5)**2,4))
    Eall=min(raw,pop)
    rhs=8*(F(15*n3,2)-F(n3*n3,40)-F(13*T,2))
    S=n2+n4
    return (1+1/lam)*Eall+(1+lam)*F(6*S*S,5)-rhs
if __name__=="__main__":
    lams={0:F(1),1:F(1),2:F(1),3:F(3,2),4:F(8,5)}
    tot=0
    for k in range(5):
        P=profiles(k); tot+=len(P)
        surv=[p for p in P if brackets(p,lams[k])>=0]
        print("k",k,"profiles",len(P),"crude survivors",len(surv))
        for p in surv[:6]: print("   ",p, float(brackets(p,lams[k])))
    print("total",tot)
