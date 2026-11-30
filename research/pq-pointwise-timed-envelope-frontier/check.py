from itertools import combinations,product
from functools import lru_cache
from random import Random

def splits(seq):
    return (p for n in range(len(seq)+1) for p in combinations(seq,n))
def live(key,t):
    return key[0]<=t<=key[1]
def covers(ids,r,keys):
    return all(any(live(keys[k],t) for k in ids) for t in range(r[0],r[1]+1))
def possible(r,keys):
    L,R=r
    return [i for i,(s,e) in enumerate(keys) if L<=s<=e<=R]
def minimum(r,keys,g=None):
    return next((len(c) for c in splits(possible(r if g is None else g,keys)) if covers(c,r,keys)),float("inf"))
def greedy(r,keys,g=None):
    t,hi=r
    j=0
    while t<=hi:
        ends=[keys[i][1] for i in possible(r if g is None else g,keys) if live(keys[i],t)]
        if not ends:return float("inf")
        t=max(ends)+1;j+=1
    return j

rng=Random(0)
pointchecks=0
for _ in range(3000):
    L,a,b,R=sorted(rng.choices(range(9),k=4))
    keyset=[tuple(sorted(rng.choices(range(-1,10),k=2))) for _ in range(8)]
    for t in range(a,b+1):
        relevant=[k for k in keyset if live(k,t)]
        safe=[k for k in relevant if L<=k[0] and k[1]<=R]
        stops=[k for k in relevant if not(live(k,L-1) or live(k,R+1))]
        assert safe==stops
        pointchecks+=1
    assert minimum((a,b),keyset,(L,R))==greedy((a,b),keyset,(L,R))

# Independent random literal covers vs greedy.
for _ in range(3000):
    r=tuple(sorted(rng.choices(range(9),k=2)))
    keyset=[tuple(sorted(rng.choices(range(-1,10),k=2))) for _ in range(8)]
    assert minimum(r,keyset)==greedy(r,keyset)

regchecks=0
for n in (1,2):
    ticks=range(1,2*n+1)
    candidates=[(a,b) for a,b in product(ticks,repeat=2) if a<=b]
    jobs=list(product(range(1,n+1),range(n+1,2*n+1)))
    best={}
    for registry in splits(candidates):
        w=sum(minimum(r,registry) for r in jobs)
        if w!=float('inf'):
            p=max(sum(live(k,t) for k in registry) for t in ticks)
            key=len(registry),p
            best[key]=min(w,best.get(key,w))
        regchecks+=1
    assert min(m for m,p in best)==2*n-1
    for m in range(2*n-1,n*n+1):
        assert min(w for (m0,p),w in best.items() if m0<=m)==2*n*n-m
        assert min(p for (m0,p),w in best.items() if m0<=m and w==2*n*n-m)==m
    assert min(w for (m,p),w in best.items() if p==1)==n**3

for n in range(1,33):
    jobs=list(product(range(1,n+1),range(n+1,2*n+1)))
    atomic=[(i,i) for i in range(1,n)]+[(n,n+1)]+[(i,i) for i in range(n+2,2*n+1)]
    boundary=[(i,n+1) for i in range(1,n+1)]+[(n,j) for j in range(n+2,2*n+1)]
    assert len(atomic)==len(boundary)==2*n-1
    assert sum(greedy(r,atomic) for r in jobs)==n**3
    assert sum(greedy(r,boundary) for r in jobs)==2*n*n-(2*n-1)

print(pointchecks,"independent guard checks,",regchecks,"exhaustive small registries,",
      "6000 greedy-vs-enumeration samples, constructive n=1..32")
