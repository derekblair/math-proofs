from fractions import Fraction as F
for k in range(3,1000):
    R=F(10,10*k+9)
    G=2-(2*k+1)*R
    assert G==F(8,10*k+9)
    assert F(1,2*k+1)<R<F(2,2*k+1)
    assert F(2,2*k+1)<F(1,3)
    assert F(2,3)+(F(1,5)-F(k,3))*2*R==R
    assert (2+(k-1)*G)/k<1
    if k==3: assert (11-38*R)/5<R
    else: assert G<F(1,5)
print("997 fixed-k exponent checks; proof above is symbolic")
from math import gcd,isqrt,prod
def floor_root(n,k):
    if k==2:return isqrt(n)
    lo,hi=0,1
    while hi**k<=n:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=n:lo=m
        else:hi=m
    return lo

def enum(P,k,l,n=1):
    if l==2*k:
        yield n
        return
    for x in range(1,floor_root(P//n,l)+1):
        yield from enum(P,k,l+1,n*x**l)

def number_test(P,k):
    p=[0]*(P+1)
    for i in range(2,P+1):
        if not p[i]:
            for t in range(i,P+1,i):
                if not p[t]:p[t]=i
    Y=floor_root(P,2*k+1)
    q=prod(i for i in range(2,Y+1) if p[i]==i)
    targets=set(enum(P,k,k))
    for v in range(1,P+1):
        w=v; full=True
        while w>1:
            pr=p[w]; exponent=0
            while w%pr==0: w//=pr;exponent+=1
            if exponent<k:full=False;break
        x=v
        g=gcd(x,q)
        t=False
        if x%g**k==0:
            while (gg:=gcd(g,x))>1:x//=gg
            t=x==1 or any(floor_root(x,d)**d==x for d in range(k,2*k+1))
        assert (v in targets)==full==t, (v,k)
    return len(targets)
for k in range(3,8):print(k,number_test(100000,k),"full integers at cap 100000")
