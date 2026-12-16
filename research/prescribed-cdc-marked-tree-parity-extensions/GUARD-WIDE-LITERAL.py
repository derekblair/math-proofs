#!/usr/bin/env python3
"""All cuts and all physical proper colorings for a 16-leaf guard falsifier."""
from itertools import combinations, permutations, product
from pathlib import Path
E=[(0, 16), (0, 20), (0, 8), (4, 12), (4, 5), (6, 3), (6, 10), (8, 18), (8, 24), (10, 14), (10, 28), (12, 26), (12, 13), (14, 7), (14, 15), (16, 1), (16, 17), (18, 6), (18, 19), (20, 4), (20, 21), (22, 9), (22, 23), (24, 22), (24, 25), (26, 2), (26, 27), (28, 11), (28, 29)]
M=[-1, 3, 1, 2, -1, 1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 2, -1, 1, -1, 3, -1, 3, -1, 3, -1, 2, -1, 2, -1, 1]
CERT=[int(x,16) for x in "10205040 9502891 14091000 a148328 a048332 54d4024 430a404 2213410 5022400 430c044 a400328 12540011 c149320 b200228 11095020 9032810 11014830 10854854 1084c852 12b0000 90b3000 2945051 c401320 ".split()]
I=[i for i,m in enumerate(M) if m<0]
adj=[[j for j,(u,v) in enumerate(E) if i in (u,v)] for i in range(len(M))]
stars={sum(1<<j for j in adj[i]) for i in I}

cuts={}
for markset in range(1,8):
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
for s in range(5):
    for ids in combinations(range(len(E)),s):
        if s==4 and len({u for j in ids for u in E[j]})!=8:continue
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
        h=[0]*4
        for i,m in enumerate(M):
            if m>=0:
                h[m]^=f[adj[i][0]]
        if h==[0]*4:
            n+=1
            if least is None or f<least:
                least=f
assert n>0
print("PASS complete full 4-flows",n,"literal",*least)
