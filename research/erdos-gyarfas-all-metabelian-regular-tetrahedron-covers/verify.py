#!/usr/bin/env python3
"""Final prime-three companion for finite metabelian regular K4 covers."""
from pathlib import Path
from itertools import combinations,product
from collections import defaultdict
import json
import runpy

DIR=Path(__file__).resolve().parent
# Supports both the published sibling directories and the source checkout.
BASE=next(p for p in [DIR.parent/"erdos-gyarfas-modular-sign-unipotent"/"verify.py",
                      DIR.parent/"modular-sign-unipotent"/"verify.py"] if p.is_file())
COMMON=runpy.run_path(str(BASE))
ID=COMMON["ID"];mul=COMMON["mul"];inv=COMMON["inv"];walk=COMMON["walk"]
C=json.loads((DIR/"charts.json").read_text())

def marker(mode,t):
    E={}
    def put(x,y,g):
        E[x,y]=g
        E[y,x]=inv(g)
    for i in [1,2,3]:put(0,i,ID)
    put(2,1,(0,0,0,1,0 if mode else 1,0))
    put(3,1,(0,0,1,t,1 if mode else 0,0 if mode else 1))
    return E

def differences(mode,t,w):
    E=marker(mode,t)
    L=walk(*w)
    h=ID
    D=defaultdict(list)
    for u,v in zip(L,L[1:]):
        D[u,h[3]].append(h)
        h=mul(h,E[u,v])
    assert h==ID
    assert len(L)-1==64
    return [tuple(x-y for x,y in zip(a,b)) for v in D.values() for a,b in combinations(v,2)]

def distinct(x,z,y,u,v,order,coef,s):
    if (u+v*s)%3:return True
    if coef:return bool((y+coef*(order//3)*(x+z*s))%order)
    return bool(y%order or (x+z*s)%3)

expect={(mode,t,s,order,c) for mode,t in product([0,1],repeat=2)
        for s in (range(3) if not mode else [0])
        for order,c in [(3,0),(9,0),(9,1),(9,2),(27,0)]
        if order!=3 or mode==0}
seen=set();max_top=0
for a in C["direct"]:
    mode,t,s,order,c=(a[k] for k in ("mode","t","s","order","coef"))
    k=mode,t,s,order,c
    assert k not in seen and k in expect
    seen.add(k)
    D=differences(mode,t,a["w"])
    cs=[c]
    if order==27:
        tmax=max(abs(y) for _,_,y,_,_,_ in D)
        max_top=max(max_top,tmax)
        assert tmax<9
        cs=[0,1,2]
    for c0 in cs:
        assert all(distinct(x,z,y,u,v,order,c0,s) for x,z,y,_,u,v in D), (k,c0)
assert seen==expect and len(seen)==38

pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
cases=set()
for a in C["uniform"]:
    assert a["t"] in (0,1) and a["t"] not in cases
    cases.add(a["t"])
    E=marker(1,a["t"])
    P=a["paths"]
    assert len(P)==6 and all(len(r)==17 for r in P)
    def trace(Q,g):
        A=[g]
        for u,v in zip(Q,Q[1:]):A.append(mul(A[-1],E[u,v]))
        return A
    def normalize(g):
        return tuple(x%3 for x in g)
    B=[(P[0][0],ID)]
    for Q in P[:3]:
        assert Q[0]==B[0][0]
        B.append((Q[-1],trace(Q,ID)[-1]))
    A=[(v,normalize(g)) for v,g in B]
    for (u,v),Q in zip(pairs,P):
        assert (Q[0],Q[-1])==(B[u][0],B[v][0])
        T=trace(Q,B[u][1])
        assert normalize(T[-1])==normalize(B[v][1])
        A.extend((z,normalize(g)) for z,g in zip(Q[1:-1],T[1:-1]))
    assert len(A)==94 and len(set(A))==94
assert cases=={0,1}
print(dict(direct=len(seen),direct_length=64,unbounded_top_difference=max_top,
           uniform=len(cases),uniform_length=16,vertices_each=94))
