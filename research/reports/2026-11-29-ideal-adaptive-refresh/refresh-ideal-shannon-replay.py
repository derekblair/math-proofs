from fractions import Fraction as Q
from collections import Counter
from random import Random
rng=Random(20261129)
def check(ww, partition, prior):
    n=len(ww); w=[Q(x,sum(ww)) for x in ww]
    q=Counter(partition)
    refs={z:Q(k,n) for z,k in q.items()}
    lam=max((abs(sum(w[x]*(-1 if (x&f).bit_count()%2 else 1) for x in range(n))) for f in range(1,n)),default=Q(0))
    rows=[{z:sum(w[x^s] for x in range(n) if partition[x]==z) for z in q} for s in range(n)]
    chi=sum(prior[s]*(rows[s][z]-refs[z])**2/refs[z] for s in range(n) for z in q)
    tau=n*max(prior)
    assert chi<=tau*lam**2*(len(q)-1)
    return lam,chi,rows
checks=0
for d in range(1,5):
    n=2**d
    for _ in range(200):
        ww=[rng.randrange(10) for _ in range(n)]
        if not sum(ww):ww[0]=1
        part=[rng.randrange(min(n,5)) for _ in range(n)]
        pr=[rng.randrange(10) for _ in range(n)]
        if not sum(pr):pr[0]=1
        check(ww,part,[Q(1,n)]*n);check(ww,part,[Q(x,sum(pr)) for x in pr]); checks+=2
for d in range(1,6):
    n=2**d
    for a in range(1,d+1):
        k=2**a
        for f in (Q(1,10), Q(2,5), Q(7,9)):
            weights=[(1-f)/n+(f if x==0 else 0) for x in range(n)]
            lam,chi,rows=check(weights,[x%k for x in range(n)],[Q(1,n)]*n)
            assert lam==f and chi==(k-1)*f*f
            gain=sum(max(r[z] for r in rows) for z in range(k))
            assert gain==1+(k-1)*f
            checks+=1
print(checks)
