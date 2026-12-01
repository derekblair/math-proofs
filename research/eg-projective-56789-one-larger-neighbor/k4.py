#!/usr/bin/env python3
"""Exact K4 cover: N9/O8/P5/P5, fixed NOL,NOR facets."""
from itertools import product
from collections import Counter,defaultdict
def edge(a,b):return tuple(sorted((a,b)))
def edges(w):return [edge(a,b) for a,b in zip(w,w[1:]+w[:1])]
def angles(w):return [(a,*edge(w[i-1],w[(i+1)%len(w)])) for i,a in enumerate(w)]
def norm(w):return min(q[i:]+q[:i] for q in (w,w[::-1]) for i in range(len(q)))
fixed=((0,1,2),(0,1,3))
E={edge(a,b) for a in range(4) for b in range(4) if a!=b}
cap=Counter({e:2 for e in E})-Counter(e for r in fixed for e in edges(r))
turns=Counter({(a,b,c):1 for a in range(4) for b,c in E if a not in (b,c)})-Counter(z for r in fixed for z in angles(r))
opts=[]
for k in range(3,7):
    for w in product(range(4),repeat=k):
        if norm(w)!=w:continue
        e=Counter(edges(w)); a=Counter(angles(w))
        if not(e-cap) and not(a-turns):opts.append((w,e,a))
models=[]
for b in (1,2): # number of unfilled walks
    for X in product(opts,repeat=b):
        W=[w for w,*_ in X]
        if W!=sorted(W):continue
        if sum((e for _,e,_ in X),Counter())!=cap:continue
        if sum((a for _,_,a in X),Counter())!=turns:continue
        models.append(W)
assert len(models)==2
for W in models:
    F=[set() for _ in range(4)]; G=[set() for _ in fixed]; J=defaultdict(list)
    def add(u,v):
        assert u!=v and v not in G[u]
        G[u].add(v);G[v].add(u)
    def vertex():
        G.append(set())
        return len(G)-1
    for i,r in enumerate(fixed):
        for v in r:F[v].add(i)
        for e in edges(r):J[e].append(i)
    for r in W:
        U=[vertex() for _ in r]
        for j,e in enumerate(edges(r)):J[e].append(U[j])
        for j,a in enumerate(r):
            ℓ=(6,5,1,1)[a]
            seq=[U[j-1],*[vertex() for _ in range(ℓ-1)],U[j]]
            for u,v in zip(seq,seq[1:]):add(u,v)
            F[a].update(seq)
    for a,b in J.values():add(a,b)
    assert [len(f) for f in F]==[9,8,5,5]
    a,b=J[0,1]
    x=next(iter(set(J[1,2])-{a})); y=next(iter(set(J[1,3])-{b}))
    z,w=J[2,3]
    assert (z in G[x]) != (w in G[x])
    assert (z in G[y]) != (w in G[y])
    if w in G[x]:z,w=w,z
    C=[a,b,y,*([w] if w in G[y] else []),z,x]
    assert len(C)==len(set(C)) and all(v in G[u] for u,v in zip(C,C[1:]+C[:1]))
    assert len(C)+2<=8<=len(C)+4
    print("N–O K4 cap",len(W)+2,"boundary walks; witness",len(C),"with two marks, lifts 8")
