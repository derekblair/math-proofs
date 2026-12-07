from fractions import Fraction as Q
from random import Random
rng=Random(128807)
def restriction(G,p,q,L,R):
    # cusp u=Lz^q, v=Rz^p, F=R^q u^p−L^p v^q
    V={}
    for (i,j),c in G.items():
        w=q*i+p*j
        V[w]=V.get(w,0)+c*L**i*R**j
    return {k:v for k,v in V.items() if v}
cases=0;maximal=0
for p,q in [(3,4),(3,5),(4,5)]:
    for a in range(300):
        L=rng.randint(1,11);R=rng.randint(1,11)
        G={(i,j):rng.randint(-30,30) for i in range(p+1) for j in range(q+1)}
        if a%3==0:
            x=rng.randint(1,9);y=rng.randint(1,9)
            G={(p,0):x*R**q,(0,q):-x*L**p,(p,q):y}
        H=restriction(G,p,q,L,R)
        top=H and min(H)==2*p*q
        if top:
            assert all(v==0 for (i,j),v in G.items() if (i,j) not in [(p,0),(0,q),(p,q)])
            assert Q(G.get((p,0),0),R**q)==-Q(G.get((0,q),0),L**p)
            maximal+=1
        if a%3==0: assert top
        cases+=1
def discrete_root(i,k):
    if i<=0:return None
    l,u=1,i+1
    while u-l>1:
        c=(l+u)//2
        if c**k>i:u=c
        else:l=c
    return l if l**k==i else None
fixtures=hits=0
from math import gcd
for p,q in [(3,4),(3,5),(4,5)]:
  for x in range(2,7):
    for y in range(2,7):
      if gcd(x,y)>1:continue
      for sign in [-1,1]:
        # Choose positive coefficients L,R with L*x^p−R*y^q=sign.
        L=sign*pow(x**p,-1,y**q)%(y**q)
        R=(L*x**p-sign)//y**q
        if R==0:
            L+=y**q;R+=x**p
        assert L*x**p-R*y**q==sign and R>0
        ys=[j for j in range(L) if (R*pow(j,q,L)+sign)%L==0]
        found=set()
        for z in ys:
            for yy in range(z or L,13,L):
                xx=discrete_root((R*yy**q+sign)//L,p)
                if xx is not None and xx<=12:found.add((xx,yy))
        want={(a,b) for a in range(1,13) for b in range(1,13) if L*a**p-R*b**q==sign}
        assert found==want and (x,y) in want
        fixtures+=1;hits+=len(want)
print(dict(cuspForms=cases,exactMaximumContact=maximal,plantedCRTFixtures=fixtures,signedRoots=hits))
