# Exploratory run (my own): 6-regular H = G of girth 7, i.e. lateral N_3 edges (C_7) allowed, e = e_lat(v) <= 3k/2.
# The profile equations now have sum r n_r = 750 - 2e and 3k = 2e + base + S_F2.
from fractions import Fraction as F
import itertools
def profiles(k):
    d=3*k; out=[]
    for e in range(0,d//2+1):
     for n6 in range(0,k+1):
      for n5 in range(0,8):
       for n4 in range(0,2*d+1):
        base=2*e+F(n4,2)+F(8*n5,5)+3*n6
        if base>d: continue
        r12=n4+2*n5+3*n6+2*e-d   # sum (r-3) n_r = 750 - 2e - 3(250 - k) = 3k - 2e
        if r12<0: continue
        for n1 in range(0,r12//2+1):
          n2=r12-2*n1; n3=250-k-(n1+n2+n4+n5+n6)
          if n3<0: continue
          assert n1+2*n2+3*n3+4*n4+5*n5+6*n6==750-2*e
          e15=5*n1
          for e55 in range(0,n5//2+1):
           for e45 in range(0,n5+1):
            for e35 in range(0,n5+1):
              e25=n5-e15-e35-e45-2*e55
              if e25<0 or e25>4*n2: continue
              e24=4*n2-e25; rem=2*n4-e24-e45
              if rem<0: continue
              for e44 in range(0,rem//2+1):
                e34=rem-2*e44; T=e34+e35
                if T>3*n3 or (3*n3-T)%2: continue
                SF2=F(3,20)*e25+F(1,4)*e34+F(2,5)*e35+F(1,2)*e44+F(13,20)*e45+F(4,5)*e55
                if base+SF2!=d: continue
                out.append(dict(e=e,n1=n1,n2=n2,n3=n3,n4=n4,n5=n5,n6=n6,e25=e25,e34=e34,e35=e35,e44=e44,e45=e45,e55=e55,T=T))
    return out
def K(e):  # crude bound on sum_i kappa_i^2, kappa_i <= 2 lambda_i + pi_i, lambda_i <= e, sum lambda = 2e, sum pi <= e(e-1)
    return (2*e+e*(e-1))**2+(2*e)**2
def margin(p,lam,mu):
    e,n1,n2,n3,n4,n5,n6,T=[p[x] for x in ('e','n1','n2','n3','n4','n5','n6','T')]
    D=T//3
    Pmax=n4+2*n5+3*n6; Psum=4*n4+10*n5+18*n6; Qmax=2*n1+n2; Qsum=2*n1+2*n2
    raw=F(Pmax*Psum+Qmax*Qsum)
    xb=F(Psum+Qsum,6); pop=6*(xb*xb+F((D+e+n1+n5)**2,4))
    Eall=(1+1/mu)*min(raw,pop)+(1+mu)*2*K(e)
    rhs=8*(F(15*n3,2)-F(n3*n3,40)-F(13*T,2))
    S=n2+n4
    return (1+1/lam)*Eall+(1+lam)*F(6*S*S,5)-rhs
if __name__=="__main__":
    from collections import Counter
    for k in (2,3,4):
        P=profiles(k)
        best=None
        for lam in [F(1),F(3,2),F(2),F(5,2),F(3)]:
          for mu in [F(2),F(4),F(8),F(16)]:
            s=sum(1 for p in P if margin(p,lam,mu)>=0)
            if best is None or s<best[0]: best=(s,lam,mu)
        s,lam,mu=best
        print("k",k,"profiles",len(P),"best crude survivors",s,"lam",lam,"mu",mu, Counter(p['e'] for p in P if margin(p,lam,mu)>=0))
