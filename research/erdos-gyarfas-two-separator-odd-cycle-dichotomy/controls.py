#!/usr/bin/env python3
"""Literal 40-vertex base. Long bipartite tiles are handled analytically."""
from itertools import combinations

A=[set()]
def add(G,a,b):
    assert a!=b
    G[a].add(b); G[b].add(a)
def node():
    A.append(set())
    return len(A)-1
def path(G,a,b,length):
    P=[a]+[node() for _ in range(length-1)]+[b]
    for u,v in zip(P,P[1:]): add(G,u,v)
    return P
def paths(G,a,b,avoid=set()):
    L=set()
    def dfs(x,P):
        if x==b:
            L.add(len(P)-1); return
        for y in G[x]-set(P)-avoid: dfs(y,P+[y])
    dfs(a,[a])
    return L
def cycles(G):
    L=set()
    for v in range(len(G)):
        def dfs(x,P):
            if len(P)>=3 and v in G[x]: L.add(len(P))
            for y in G[x]-set(P):
                if y>v: dfs(y,P+[y])
        dfs(v,[v])
    return L
T=[]
for _ in range(3):
    u,v,p=(node() for _ in range(3)); T.append(p)
    add(A,0,u); path(A,u,v,5); path(A,u,v,7); add(A,v,p)
assert len(A)==40 and cycles(A)=={12}
for p,q in combinations(T,2):
    assert paths(A,p,q,set(T)-{p,q})=={14,16,18}
    rep={q:p}
    G=[set() for _ in A]
    for x in range(len(A)):
        for y in A[x]:
            if x<y:add(G,rep.get(x,x),rep.get(y,y))
    assert 16 in cycles(G)
G=[set() for _ in A]
for x in range(len(A)):
    for y in A[x]:
        if x<y:add(G,T[0] if x in T else x,T[0] if y in T else y)
assert 16 in cycles(G)
E=list(combinations(T,2))
for mask in (3,5,6,7):
    G=[a.copy() for a in A]
    for j,(p,q) in enumerate(E):
        if mask>>j&1:add(G,p,q)
    assert 16 in cycles(G)
print('40 vertices, internal cycles {12}, every terminal pair {14,16,18}')
print('all 3 pair identifications, triple identification, and all 4 edge covers create C16')
