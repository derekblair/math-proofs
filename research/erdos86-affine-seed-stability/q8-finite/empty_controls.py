#!/usr/bin/env python3
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,random
from check_controls import local_graph

E,Q=local_graph(8)
S=set(E)
def edge(u,v):return tuple(sorted((u,v)))
def ds(e):return (e[0]^e[1]).bit_length()-1
def ext(e,j):
    a,b=e;k=1<<j
    return frozenset((e,edge(a^k,b^k),edge(a,a^k),edge(b,b^k)))
def incidence(j,missing):
    return {ext(e,k):e for e in missing for k in range(8) if k not in (j,ds(e))}
# Normalize one oriented opposite square; all others are scanned.
first=[(0,2),(1,3)]
I=incidence(0,first)
single=common=0
for q in Q:
    for d in {ds(e) for e in q}:
        if d==0:continue
        mis=sorted(e for e in q if ds(e)!=d)
        J=incidence(d,mis)
        L=I.keys()&J.keys()
        if not L:continue
        assert len({I[x] for x in L})==len({J[x] for x in L})==1
        e=I[next(iter(L))]; f=J[next(iter(L))]
        if e!=f:
            assert len(L)==1
            single+=1
        else:
            assert all(e in x for x in L)
            common+=1
# Verify the one-opposite fixed-vertex claim, outside its common missing edge.
for v in range(256):
    P=[x for x in I if v in {a for e in x for a in e}]
    if v not in {v for e in first for v in e}:
        assert len(P)<=1

def check_moment(T):
    H=Counter(len(q&T) for q in Q)
    D=Counter(x for e in T for x in e)
    o=sum(len(q&T)==2 and len({ds(e) for e in q&T})==1 for q in Q)
    assert H[4]==0
    assert H[0]-o==sum(n*(n-1)//2 for n in D.values())-7*len(T)+1792

rng=random.Random(8987)
root=ext((0,1),1)
external=range(2,8)
cases=0
for h in range(5):
    for _ in range(120):
        # In the six translated squares, select missing root-side edges.
        # Each corner is an endpoint of precisely three such missing edges,
        # so its first-shell tournament can assign exactly three outdegree 3s.
        # Build a guaranteed balanced list instead: three instances of each
        # of two opposite root edges. All four corners occur three times.
        e0=rng.choice(sorted(root))
        e1=next(e for e in root if ds(e)==ds(e0) and e!=e0)
        chosen=rng.sample([e0]*3+[e1]*3,6)
        T={edge(v,v^(1<<i)) for i in external for v in range(4)}
        for i,banned in zip(external,chosen):
            T.update(edge(x^(1<<i),y^(1<<i)) for x,y in root if (x,y)!=banned)
        for v in range(4):
            yes=[i for i,z in zip(external,chosen) if v in z]
            no=[i for i,z in zip(external,chosen) if v not in z]
            order=rng.sample(yes,3)+rng.sample(no,3)
            for i,j in combinations(range(6),2):
                u,w=(order[i],order[j]) if 1<=((j-i)%6)<=3 else (order[j],order[i])
                T.add(edge(v^(1<<u),v^(1<<u)^(1<<w)))
        for v in rng.sample(range(4),h):
            d=rng.choice(list(external))
            T.remove(edge(v,v^(1<<d)))
            j=next(j for j in external if j!=d and edge(v^(1<<d),v^(1<<d)^(1<<j)) not in T)
            T.add(edge(v^(1<<d),v^(1<<d)^(1<<j)))
        D=Counter(x for e in T for x in e)
        assert all(D[v^(1<<i)]==5 for v in range(4) for i in external)
        f=sum(edge(v^(1<<d),v^(1<<d)^(1<<e)) in T for v in range(4) for d in external for e in external if e!=d)
        B=sum(30-D[v]*(D[v]-1)//2 for v in range(4))-f
        Qdef=sum(3-len(T&ext((0^(1<<d),1^(1<<d)),1)) for d in external)
        assert B+2*Qdef==4*h
        check_moment(T)
        cases+=1
check_moment(set(map(tuple,json.loads(Path('NONODD-682.json').read_text()))))
print('normalized witness-pair controls',single,common,'fixed-vertex controls',256)
print('empty-root horn and exact moment controls',cases,'plus the 682-edge example')
