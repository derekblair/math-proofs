#!/usr/bin/env python3
"""All cuts and all physical proper colorings for a 12-leaf guard falsifier."""
from itertools import combinations, permutations, product
from pathlib import Path
E=[(0,18),(0,14),(0,6),(4,2),(4,5),(6,20),(6,7),(8,3),(8,12),(10,1),(10,16),(12,9),(12,13),(14,4),(14,15),(16,11),(16,17),(18,10),(18,19),(20,8),(20,21)]
M=[-1,1,1,0,-1,0,-1,2,-1,2,-1,0,-1,1,-1,2,-1,2,-1,0,-1,1]
CERT=[int(x,16) for x in "10291 114348 110352 44cd0 14b280 145414 aa8 c5450 12c148 128152 12821 40cca c144a".split()]
I=[i for i,m in enumerate(M) if m<0]
adj=[[j for j,(u,v) in enumerate(E) if i in (u,v)] for i in range(len(M))]
stars={sum(1<<j for j in adj[i]) for i in I}

cuts={}
for markset in (1,2,3):
    forced=sum(1<<i for i,m in enumerate(M) if m>=0 and markset>>m&1)
    for im in range(1<<len(I)):
        vertexcut=forced|sum(1<<i for h,i in enumerate(I) if im>>h&1)
        cut=sum(1<<j for j,(x,y) in enumerate(E) if (vertexcut>>x ^ vertexcut>>y)&1)
        cuts[cut]=(vertexcut,markset)
assert min(x.bit_count() for x in cuts)==4
for c in CERT:
    assert c in cuts
    assert c.bit_count()>=5 and c.bit_count()%2
    assert sum((c & x).bit_count()>1 for x in stars)==0
guard_checks=0
star_hits=[]
for s in range(4):
    for ids in combinations(range(len(E)),s):
        guard=sum(1<<j for j in ids)
        if all(guard & c for c in CERT):
            assert guard in stars
            star_hits.append(guard)
        else:
            guard_checks+=1
print("PASS robust min4; exact odd matching certified cuts",len(CERT),"; guards missed",guard_checks,"only-star hits",len(star_hits))

def verts(u, e):
    x,y=E[e]
    return x^y^u

def choices(u,t,stem):
    if M[u]>=0:
        yield [(t,stem)]
        return
    es=[e for e in adj[u] if e!=t]
    remain=[c for c in [1,2,3] if c!=stem]
    for cs in permutations(remain):
        for vs in product(*(list(choices(verts(u,e),e,c)) for e,c in zip(es,cs))):
            yield [(t,stem),*sum(vs,[])]

n=0
least=None
for start in permutations([1,2,3]):
    for vs in product(*(list(choices(verts(0,e),e,c)) for e,c in zip(adj[0],start))):
        a=dict(sum(vs,[]))
        f=[a[j] for j in range(len(E))]
        h=[0,0,0]
        for i,m in enumerate(M):
            if m>=0:
                h[m]^=f[adj[i][0]]
        if h==[0,0,0]:
            n+=1
            if least is None or f<least:
                least=f
assert n>0
print("PASS complete full 4-flows",n,"literal",*least)
