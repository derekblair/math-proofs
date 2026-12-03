from modular_rows import *
from random import Random
rng=Random(9234)
cases=0
for L in range(1,201):
    for p in (3,4,5):
        for a in (1,2,5,16,53,L-1):
            if gcd(a,L)!=1:continue
            assert power_roots(a,p,L)==[r for r in range(L) if pow(r,p,L)==a%L]
            cases+=1
print("literal unit-root controls",cases)
wins=0; n=0
for _ in range(160):
    p,q=rng.sample([3,4,5],2)
    u,v=rng.randrange(2,60),rng.randrange(2,60)
    if gcd(u,v)>1:continue
    a,b=u**p,v**q
    K=pow(a,-1,b); L=(K*a-1)//b
    if not L:continue
    for sign in (1,-1):
        exact=row(K,L,p,q,sign,1,65,1,65)
        want=[(i,j) for i in range(1,66) for j in range(1,66) if K*i**p-L*j**q==sign]
        assert exact==want
        n+=1;wins+=len(exact)
print("literal unequal-exponent row checks and positive hits",n,wins)
