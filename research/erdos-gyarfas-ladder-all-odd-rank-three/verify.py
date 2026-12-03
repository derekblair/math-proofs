#!/usr/bin/env python3
"""Integer projection charts and exact exceptional primes for ladder descent."""
from collections import Counter
from pathlib import Path
from itertools import combinations,product
from functools import reduce
from math import gcd
import json
A=json.loads(Path(__file__).with_name("charts.json").read_text())
Z=(0,0,0,0)
EDGE={}
E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def put(a,b,v):
    EDGE[a,b]=v
    EDGE[b,a]=tuple(-x for x in v)
for i in range(5):put(i,5+i,Z)
for i in range(4):put(i,i+1,Z);put(5+i,6+i,tuple(int(j==i)for j in range(4)))

def geometry(P,projection):
    assert len(P)==6
    ell=len(P[0])-1
    assert ell in (2,4,8,16,32) and all(len(w)==ell+1 for w in P)
    O=projection(Z)
    def tr(Q,a):
        S=[(Q[0],a)]
        for u,v in zip(Q,Q[1:]):
            a=projection(tuple(x+y for x,y in zip(a,EDGE[u,v])))
            S.append((v,a))
        return S
    B=[(P[0][0],O)]
    for Q in P[:3]:
        assert Q[0]==B[0][0]
        B.append(tr(Q,O)[-1])
    V=B[:]
    for (u,v),Q in zip(E,P):
        assert Q[0]==B[u][0]
        W=tr(Q,B[u][1])
        assert W[-1]==B[v]
        V.extend(W[1:-1])
    assert len(V)==6*ell-2 and len(set(V))==len(V)
    return V

def differences(V):
    return {tuple(x-y for x,y in zip(v,w))for (a,v),(b,w) in combinations(V,2)if a==b}

def prim(v):
    d=reduce(gcd,v)
    s=1 if next(x for x in v if x)>0 else -1
    return tuple(s*x//d for x in v)

def primes(n):
    K=set();q=2
    while q*q<=n:
        if n%q==0:
            K.add(q)
            while n%q==0:n//=q
        q+=1
    if n>1:K.add(n)
    return K

def finite_line(v,p):
    h=tuple(x%p for x in v)
    if not any(h):return h
    c=pow(next(x for x in h if x),p-2,p)
    return tuple(x*c%p for x in h)

def proj_line(v):
    i=next((i for i,x in enumerate(v)if abs(x)==1),None)
    assert i is not None
    return lambda x:tuple(y-x[i]//v[i]*v[j] for j,y in enumerate(x))

G=[differences(geometry(P,lambda x:x))for P in A["generic"]]
assert len(G)==4
R=[{prim(v)for v in D}for D in G]
common=set.intersection(*R)
B={}
for a in A["special"]:
    v=tuple(a["v"])
    assert v in common and v not in B
    B[v]=differences(geometry(a["paths"],proj_line(v)))
assert set(B)==common and len(B)==12

P=set()
for D in G+list(B.values()):
    for v in D:P.update(primes(reduce(gcd,v)))
for a,b in product(R[0],set.union(*R)):
    g=reduce(gcd,(a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(4),2)))
    P.update(primes(g))
assert P=={2,3,5,7}
need=set()
for p in P-{2,3}:
    assert all(all(any(x%p for x in w)for w in D)for D in G)
    C=set.intersection(*[{finite_line(v,p)for v in D}for D in G])
    for v,D in B.items():
        if all(any(x%p for x in w)for w in D):C.discard(finite_line(v,p))
    need.update((p,v)for v in C)
seen=set()
for a in A["finite_charts"]:
    p,H=a["p"],int(a["H"])
    elems=[tuple(i//p**j%p for j in range(4))for i in range(p**4)if (H>>i)&1]
    assert len(elems)==p
    v=finite_line(next(x for x in elems if any(x)),p)
    assert set(elems)=={tuple(k*x%p for x in v)for k in range(p)}
    k=p,v
    assert k in need and k not in seen
    seen.add(k)
    def f(x):return min(tuple((a+b)%p for a,b in zip(x,v))for v in elems)
    geometry(a["paths"],f)
assert seen==need and len(seen)==6
print(dict(integral=len(G),directions=len(B),exceptional_primes=sorted(P),finite=dict(Counter(p for p,v in seen))))
