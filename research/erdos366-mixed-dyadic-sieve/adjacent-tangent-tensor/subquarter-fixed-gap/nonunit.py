from math import gcd
from itertools import product

def val(n,q):
    e=0
    while n%q==0:n//=q;e+=1
    return e

def roots(p,q,e,m):
    d=val(m,q)
    Q=q**e
    if d>=e:return range(0,Q,q**((e+p-1)//p))
    if d%p:return []
    M=q**(e-d);scale=q**(d//p)
    ur=[x for x in range(1,M) if gcd(x,q)==1 and pow(x,p,M)==m//(q**d)%M]
    return sorted(scale*(x+M*j) for x,j in product(ur,range(q**(d-d//p))))

n=0
for p,q,e in product((3,4,5),(2,3,5,7),range(1,6)):
    Q=q**e
    if Q>4000:continue
    for d,w in product(range(0,e+2),(1,2,3,13)):
        m=q**d*w
        target=[x for x in range(Q) if pow(x,p,Q)==m%Q]
        assert list(roots(p,q,e,m))==target
        n+=1
print(n,"exact nonunit prime-power controls")
