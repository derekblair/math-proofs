from itertools import product, combinations
from collections import deque
from random import Random

def subsets(n):
    return [tuple(k for k in range(n) if x>>k&1) for x in range(1<<n)]
def enc(W,c,m):
    return sum(c[k] for k in W)%m
def mi(W,n): return min(W,default=n)
def collide(n):
    S=subsets(n); tested=0
    for m in range(1,1<<n):
        for c in product(range(m),repeat=n):
            A={}; hit=False
            for W in S:
                t=enc(W,c,m)
                if t in A:
                    U=A[t]; X=set(W)-set(U); Y=set(U)-set(W)
                    assert enc(X,c,m)==enc(Y,c,m) and mi(X,n)!=mi(Y,n)
                    hit=True
                    break
                A[t]=W
            assert hit; tested+=1
    c=[1<<k for k in range(n)]
    assert len({enc(W,c,1<<n) for W in S})==1<<n
    return tested
print("deterministic short cyclic encoders exhaustively rejected:",[collide(k) for k in (1,2,3)])

def row_dist(edges,start,end,n):
    Q=deque([(start,0)]); seen={start}
    while Q:
        u,d=Q.popleft()
        if u==end:return d
        for v in edges[u]:
            if v not in seen:Q.append((v,d+1));seen.add(v)
    return n+10

def graph_dist(n,groups,S,T):
    D=[]
    for G in groups:
        a=[[],[]]; loc={}
        for k,d in G.items():
            i=len(a); loc[k]=(i,i+d)
            for t in range(d+1):a.append([i+t+1] if t<d else [])
        for k,(u,v) in loc.items():
            if k in S:a[0].append(u)
            if k in T:a[v].append(1)
        D.append(row_dist(a,0,1,n))
    return tuple(D)
rng=Random(251403)
cases=0
for n in range(1,9):
    for b in range(1,n+1):
        G=[{k:k-i for k in range(i,min(i+b,n))} for i in range(0,n,b)]
        rec=[{k for k,d in g.items() if all(d<dd for j,dd in g.items() if j>k)} for g in G]
        assert set.union(*rec)==set(range(n))
        for _ in range(100):
            A={k for k in range(n) if rng.randrange(2)}
            B={k for k in range(n) if rng.randrange(2)}
            D=graph_dist(n,G,A,B)
            found=[(i*b+d-2) for i,d in enumerate(D) if d!=n+10]
            assert mi(found,n)==mi(A&B,n)
            cases+=1
# Distinct singleton signatures do not alone suffice: clipping by a later
# witness can make such a signature invisible in every gadget.
G=[{0:2,1:0,2:1},{0:2,1:1,2:0}]
assert len({graph_dist(3,G,{i},{i}) for i in range(3)})==3
assert graph_dist(3,G,{0,1,2},{0,1,2})==graph_dist(3,G,{1,2},{1,2})
print("isolated transit exact shortest-distance controls:",cases)

cases=0
for n in range(2,20):
    for b in range(1,n):
        p=n-b
        wanted={(i,j) for i in range(p) for j in range(n) if rng.random()<.25}
        A=[[int(k==i and i<p or k==p) for k in range(n)] for i in range(n)]
        B=[[int(k==p or k<p and (k,j) not in wanted) for j in range(n)] for k in range(n)]
        actual={(i,j) for i in range(p) for j in range(n)
                if next(k for k in range(n) if A[i][k] and B[k][j])>=p}
        assert all(any(A[i][k] and B[k][j] for k in range(p,n)) for i in range(n) for j in range(n))
        assert actual==wanted
        cases+=1
print("arbitrary masks with dense actual selected-block output:",cases)
