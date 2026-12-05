from itertools import product
from collections import Counter
pairs = list((i,j) for i in range(5) for j in range(i+1,5))
def dot(x,y):return (x&y).bit_count()&1
def signature(v): return sum(((v>>i&1)*(v>>j&1))<<h for h,(i,j) in enumerate(pairs))
def direct(n, W):
    k=n.bit_length()-1
    return sum(prod(W(idx,sum(((x>>idx)&1)<<i for i,x in enumerate(X))) for idx in range(k))
               for X in product(range(n),repeat=5) if all(not dot(X[i],X[j]) for i,j in pairs))
def prod(Z):
    v=1
    for z in Z:v*=z
    return v
def dp(k,W):
    c={0:1}
    for i in range(k):
        out=Counter()
        for s,val in c.items():
            for v in range(32):out[s^signature(v)]+=val*W(i,v)
        c=out
    return c[0]
for k in [1,2,3]:
    n=1<<k
    for seed in range(7):
        def W(i,v):return ((i+5)*(v+12)*(seed+1)+3*(v^seed))%11-5
        assert direct(n,W)==dp(k,W)
    for rows in range(1,1<<n):
        A=[x for x in range(n) if (rows>>x)&1]
        B=[y for y in range(n) if all(not dot(x,y) for x in A)]
        assert len(A)*len(B)<=n
for k in range(1,7):
    n=1<<k
    e=sum(not dot(x,y) for x,y in product(range(n),repeat=2))
    assert e==n*(n+1)//2
    for x,y in product(range(n),repeat=2):
        common=sum(not dot(x,z) and not dot(y,z) for z in range(n))
        assert common*4>=n
print("21 signed coordinate DP cases, 273 maximal-column rectangle checks, six exact triangle/codegree orders PASS")
