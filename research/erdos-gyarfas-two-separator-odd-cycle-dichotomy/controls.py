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

def heawood():
    G=[set() for _ in range(14)]
    for i in range(7):
        for j in (0,1,3):
            add(G,i,7+(i+j)%7)
    assert all(len(a)==3 for a in G)
    assert 4 not in cycles(G)
    return G
def copy_into(G,K):
    o=len(G)
    G.extend({o+x for x in a} for a in K)
    return o
def kill_edge(G,a,b):
    G[a].remove(b);G[b].remove(a)
def collapse(G,deleted,rep):
    out=[set() for _ in G]
    for x,vs in enumerate(G):
        if x in deleted:continue
        for y in vs:
            if x<y and y not in deleted:
                add(out,rep.get(x,x),rep.get(y,y))
    return [s for s in out]  # removed vertices remain isolated for labels
def even(G): return {x for x in cycles(G) if x%2==0}

# Adjacent deleted defects include the root's unique branch incidence.
# The local b-root fusion raises each local root contribution from 1 to 3.
H=[set()]; dead=set(); rep={}
for _ in range(2):
    o=copy_into(H,heawood()); x=len(H); H.extend([set(),set()])
    add(H,0,x);add(H,x,x+1);add(H,x+1,o)
    dead|={x,x+1};rep[o]=0
assert len(H[0])==2
before=even(H)
G=collapse(H,dead,rep)
assert len(G[0])==6 and min(len(v) for v in G if v)>=3 and even(G)==before
print('adjacent-defect root merges: root raises from 2 to 6, exact even spectrum preserved')

# Local same-part additions do not alter root degree; suppress at the end.
H=[set()]; tips=[]; repairs=[]
for _ in range(2):
    K=heawood();kill_edge(K,0,7)
    o=copy_into(H,K);add(H,0,o);tips.append(o);repairs.append((o+7,o+8))
before=even(H)
for a,b in repairs:add(H,a,b)
assert len(H[0])==2 and even(H)==before
for x in tips:kill_edge(H,0,x)
add(H,*tips)
assert min(len(v) for v in H if v)>=3 and even(H)==before
print('degree-two root suppression: bridge restores minimum degree and exact even spectrum')
