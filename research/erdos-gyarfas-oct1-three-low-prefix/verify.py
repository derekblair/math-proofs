#!/usr/bin/env python3
"""Independent verifier: all paths and cycles run on literal unit edges."""
from pathlib import Path
from itertools import product, combinations, permutations
import json, sys

root=Path(__file__).resolve().parent
rows=json.loads((root/'augmented.json').read_text())
base=1+max(max(u,v) for u,v,_ in rows)
c,z,w,a,t=8,9,10,11,12
F=[set() for _ in range(base)]
for u,v,length in rows:
    trail=[u,*range(len(F),len(F)+length-1),v]
    F.extend(set() for _ in range(length-1))
    for x,y in zip(trail,trail[1:]):
        assert x!=y and y not in F[x]
        F[x].add(y);F[y].add(x)
n=len(F)
P={1<<i for i in range(2,(2*n+3).bit_length()+1)}

def mask(X): return sum(1<<u for u in X)
def neighbors(G,u): return G[u]
def paths(G,start,stop,*,marked=None):
    A,V=set(),set()
    work=[(start,1<<start,0)]
    while work:
        u,M,d=work.pop()
        if u==stop:
            (A if marked is None or not M>>marked&1 else V).add(d)
            continue
        work.extend((v,M|1<<v,d+1) for v in G[u] if not M>>v&1)
    return A,V

def avoid(G,k):
    return [set() if u==k else S-{k} for u,S in enumerate(G)]
def augment(G,i,j):
    assert i!=j and j not in G[i]
    R=[S.copy() for S in G]
    R[i].add(j);R[j].add(i)
    return R

def cycling(G):
    L=set()
    # Every cycle contains a base vertex: deleting all base vertices
    # leaves vertex-disjoint interiors of weighted edges (paths).
    for k in range(base):
        work=[(k,(1<<(k+1))-1,0)]
        while work:
            v,M,d=work.pop()
            if d>=2 and k in G[v]: L.add(d+1)
            work.extend((w_,M|(1<<w_),d+1) for w_ in G[v] if not M>>w_&1)
    return L

def connected(G,skip=()):
    keep={i for i,A in enumerate(G) if A}-set(skip)
    todo=[next(iter(keep))];seen=set()
    while todo:
        u=todo.pop()
        if u not in seen: seen.add(u);todo.extend((G[u]&keep)-seen)
    return seen==keep

def color(G):
    col={0:0};todo=[0]
    while todo:
        u=todo.pop()
        for v in G[u]:
            if v not in col: col[v]=1-col[u];todo.append(v)
            assert col[v]!=col[u]
    assert len(col)==len(G)
    return col

def hit(X,Y={0},offset=0):
    return min((u+v+offset for u in X for v in Y if u+v+offset in P),default=None)

support=[]
print("literal expanded fragment:",n,"vertices",sum(map(len,F))//2,"edges")
assert connected(F) and all(connected(F,[x]) for x in range(n))
R=avoid(F,c)
assert connected(R) and all(connected(R,[x]) for x in range(n) if x!=c)
assert {a,t}==F[c] and all(len(F[v])==3 for v in (a,t))
assert all(len(F[v])==2 for v in (c,z,w))
assert max(map(len,F))==3 and min(map(len,F))==2
col=color(F); assert col[c]==col[z]==col[w]!=col[a]==col[t]
C=cycling(F); assert C and not C&P
print("all literal internal cycle lengths",len(C),"range",min(C),max(C),"; no power of two")

U=[]
for p,q,r in [(z,w,c),(c,w,z),(c,z,w)]:
    A,V=paths(F,p,q,marked=r)
    U.append(A|V)
    witnesses=(hit(A),hit(A,offset=2),hit(V))
    assert all(witnesses);support.extend(witnesses)
    print("p,q,r",p,q,r,"avoid-D, avoid-D-2+2, through-D",witnesses)
M=[hit(x,y) for x,y in product(U,repeat=2)]
assert all(M);support.extend(M)
print("nine pair-sum hits",M)

H=augment(R,z,w); J=augment(R,a,t)
S,_=paths(H,a,t);T,_=paths(J,z,w)
E={x for x in S if x%2==0};Ev={x for x in T if x%2==0}
assert S-E==T-Ev and not hit(S,offset=2) and hit(T,offset=2)
assert E==paths(R,a,t)[0] and Ev==paths(R,z,w)[0]
assert not cycling(H)&P and not cycling(J)&P
assert hit(S) and hit(S,offset=1) and hit(T) and hit(T,offset=1)
for x,y in [(S,S),(S,T),(T,T)]:
    W=[hit(x,y,j) for j in range(3)]
    assert all(W);support.extend(W)
    print("two-pole self or mixed shift 0/1/2 hits",W)
for p,q in [(a,t),(t,a)]:
    gp=avoid(H,p)
    W=[hit(paths(gp,u,q)[0],offset=1) for u in sorted(H[p])]
    assert len(W)==2 and all(W);support.extend(W)
    print("two actual portal-arm hits",p,W)

types=[]
for G,port in [(H,(a,t)),(J,(z,w))]:
    for p,q in (port,port[::-1]):
        tri=[q,*sorted(G[p])]
        assert len(tri)==len(set(tri))==3
        gp=avoid(G,p)
        types.append(tuple(paths(gp,i,j)[0] for i,j in combinations(tri,2)))
for i,j in combinations(range(5),2):
    if j==4: continue
    # comparisons with distinct type IDs
    table=[[hit(x,y,2) for y in types[j]] for x in types[i]]
    W=[min((table[k][p[k]] for k in range(3) if table[k][p[k]] is not None),default=None)
       for p in permutations(range(3))]
    assert all(W);support.extend(W)
    print("splice distinct",i,j,"six matching powers",W)
for i in range(4):
    table=[[hit(x,y,2) for y in types[i]] for x in types[i]]
    W=[min((table[k][p[k]] for k in range(3) if table[k][p[k]] is not None),default=None)
       for p in permutations(range(3))]
    assert all(W);support.extend(W)
    print("splice self",i,"six matching powers",W)

# Certify degree completion socket allocation without materializing the
# astronomical large-girth Cayley graph (whose construction is analytic).
deg3_stubs=[[v for v,G in enumerate(F) if len(G)==2 and v not in (c,z,w) and col[v]==j] for j in (0,1)]
delta=len(deg3_stubs[0])-len(deg3_stubs[1])
assert delta%3==0
virtual=[S.copy() for S in R]
if delta:
    abundant=int(delta<0);sparse=1-abundant
    for _ in range(abs(delta)//3):
        added=len(virtual)
        sockets=[deg3_stubs[abundant].pop() for _ in range(3)]
        assert len(set(sockets))==3
        virtual.append(set(sockets))
        for u in sockets:virtual[u].add(added)
assert len(deg3_stubs[0])==len(deg3_stubs[1])
for u,v in zip(*deg3_stubs):
    virtual[u].add(v);virtual[v].add(u)
assert connected(virtual) and all(connected(virtual,[x]) for x in range(len(virtual)) if x!=c)
print("verified rooted completion socket counts before balancing",delta,"; new vertices",abs(delta)//3)
print("largest needed witness cutoff",max(support))
