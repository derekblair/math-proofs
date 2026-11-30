from itertools import combinations,product
from math import comb,isqrt

def bal(n,k,t):
    q,r=divmod(n,k)
    return k+min(t,r)*max(0,q-1)+(min(t,k)-min(t,r))*max(0,q-2)

def fast(n,t):
    points={1,n}
    k=1
    while k<=n:
        j=n//(n//k)
        points.update((k,j,max(k,min(j,t-1)),max(k,min(j,t))))
        k=j+1
    return min(bal(n,k,t) for k in points)

def comps(n,k,maxx=None):
    if k==0:
        if n==0: yield ()
        return
    for x in range(min(n,maxx or n),0,-1):
        for a in comps(n-x,k-1,x): yield (x,)+a

def brute_partition(gs,t):
    best=0
    for r in product(*(range(s+1) for s in gs)):
        if sum(r)<=t:
            best=max(best,sum(s-x if x else 1 for s,x in zip(gs,r)))
    return best

def brute_cover(labels, t):
    n=len(labels); group=set().union(*map(set,labels)); gm={a:sum(1<<i for i,l in enumerate(labels) if a in l) for a in group}
    out = 0
    for r in range(t+1):
        for rr in combinations(range(n),r):
            bad=sum(1<<i for i in rr); allgood=(1<<n)-1-bad
            eligible=[m for m in gm.values() if not m&bad]
            out=max(out,min(sub.bit_count()+(allgood&~union(sub,eligible)).bit_count() for sub in range(1<<len(eligible))))
    return out

def union(sub, masks):
    r=0
    for i,m in enumerate(masks):
        if sub>>i&1:r|=m
    return r

partitions=0
for n in range(2,12):
    for t in range(2,n):
        for k in range(1,n+1):
            a=list(comps(n,k))
            scores=[brute_partition(gs,t) for gs in a]
            for gs,v in zip(a,scores):
                assert v==k+sum(max(0,s-2) for s in gs[:t])
            assert bal(n,k,t)==min(scores)
            partitions+=len(a)
        assert min(bal(n,k,t) for k in range(1,n+1))==fast(n,t)

for n in range(2,500):
    for t in (2,3,5,n//4,n//2,n-1):
        if 2<=t<n:
            h=fast(n,t)
            assert h==min(bal(n,k,t) for k in range(1,n+1))
            if t*4>=n:
                assert h==(n+1)//2

def cl(q,d,t):
    return max(q-d+1,*(q-min(d*r,q)+comb(min(d*r,q),d)-r for r in range(1,t+1)))

def grid(q,d,t):
    return max(q,*(d*(q-min(r,q))+min(r,q)**d-r for r in range(1,t+1)))

for q,d in ((4,2),(5,2),(4,3),(5,3),(5,4)):
    labels=list(combinations(range(q),d))
    for t in range(1,len(labels)):
        assert brute_cover(labels,t)==cl(q,d,t)
for q,d in ((2,2),(3,2),(2,3)):
    labels=[tuple((j,x) for j,x in enumerate(p)) for p in product(range(q),repeat=d)]
    for t in range(1,len(labels)):
        assert brute_cover(labels,t)==grid(q,d,t)
print("partitions",partitions,"bounded_clique_grid_exact")
for n,t in ((64,4),(2016,3)):
    print(n,t,"two-slot",fast(n,t))
print("2016,3, three-slot",cl(64,2,3),"ctbytes",(cl(64,2,3)*1120),"directbytes",(2016-3)*1120)

from fractions import Fraction
triples=0
for f in range(1,7):
    for t in range(f+1,24):
        for h in range(1,60):
            q=min(h,t//f)
            rate=Fraction(q,h)
            err=sum(q*rate**i for i in range(f))
            endpoint=(h+err)/(rate**f)
            assert endpoint == Fraction(h**(f+1),q**f) + sum(Fraction(h**i,q**(i-1)) for i in range(1,f+1))
            assert endpoint <= Fraction((f+1)*h**(f+1),q**f)
            triples+=1
print("parallel peeling recurrence controls",triples)

from collections import deque
from random import Random

def cut_header(edges, revoked, q):
    # q left vertices, q right vertices, and then the source and sink.
    src,sink=2*q,2*q+1
    cap=[[0]*(2*q+2) for _ in range(2*q+2)]
    badL={edges[i][0] for i in revoked}; badR={edges[i][1] for i in revoked}
    for v in range(q):
        if v not in badL:cap[src][v]+=1
        if v not in badR:cap[q+v][sink]+=1
    val=0
    for i,(u,v) in enumerate(edges):
        if i in revoked:continue
        gl,gr=u not in badL,v not in badR
        if gl and gr:cap[u][q+v]+=1
        elif gl:cap[u][sink]+=1
        elif gr:cap[src][q+v]+=1
        else:val+=1
    while True:
        todo=deque([src]); parent={src:None}
        while todo and sink not in parent:
            u=todo.popleft()
            for v,c in enumerate(cap[u]):
                if c and v not in parent:
                    parent[v]=u;todo.append(v)
        if sink not in parent:return val
        u=sink; shift=10**9
        while u!=src:
            v=parent[u]; shift=min(shift,cap[v][u]); u=v
        u=sink;val+=shift
        while u!=src:
            v=parent[u]; cap[v][u]-=shift; cap[u][v]+=shift;u=v

def literal(edges,revoked,q):
    badL={edges[i][0] for i in revoked}; badR={edges[i][1] for i in revoked}
    return min(A.bit_count()+B.bit_count()+
        sum(1 for i,(u,v) in enumerate(edges) if i not in revoked and not A>>u&1 and not B>>v&1)
        for A in range(1<<q) for B in range(1<<q)
        if all(not A>>u&1 for u in badL) and all(not B>>v&1 for v in badR))

rng=Random(0x5245)
controls=0
for q in range(2,6):
    for _ in range(28):
        edges=[(rng.randrange(q),rng.randrange(q)) for _ in range(rng.randrange(2,9))]
        for t in range(min(len(edges),4)):
            for R in combinations(range(len(edges)),t):
                assert cut_header(edges,set(R),q)==literal(edges,set(R),q)
                controls+=1
print("bipartite integral cut versus literal controls",controls)
