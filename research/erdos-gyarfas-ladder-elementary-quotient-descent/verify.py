#!/usr/bin/env python3
"""Tetrahedron subdivisions in elementary-abelian angular ladder covers."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json
A=json.loads(Path(__file__).with_name("charts.json").read_text())
K=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
edge={}
O=(0,0,0,0)
for a,b,g in [(i,5+i,O)for i in range(5)]+[(i,i+1,O)for i in range(4)]+[(5+i,6+i,tuple(int(j==i)for j in range(4)))for i in range(4)]:
    edge[a,b]=g
    edge[b,a]=tuple(-v for v in g)

def enc(v,p):return sum(x*p**i for i,x in enumerate(v))
def dec(v,p):return tuple(v//p**i%p for i in range(4))
def canonical(v,p):
    return tuple(x*pow(next(k for k in v if k),p-2,p)%p for x in v)
E={}
for p in [2,3]:
    E[p]={1}
    for v in product(range(p),repeat=4):
        if not any(v) or v!=canonical(v,p):continue
        E[p].add(sum(2**enc(tuple(x*i%p for x in v),p) for i in range(p)))
S=set()
stats=Counter()
for row in A:
    p,H,e,P=(row[k]for k in ("p","H","ell","paths"))
    H=int(H)
    assert H in E[p] and (p,H) not in S
    assert len(P)==6 and e in (2,4,8,16) and all(len(q)==e+1 for q in P)
    S.add((p,H));stats[p]+=1
    def reduce(v):
        u=tuple(x%p for x in v)
        return min(enc(tuple((x+y)%p for x,y in zip(u,dec(w,p))),p) for w in range(p**4) if H>>w&1)
    def trace(q,z):
        V=[(q[0],z)]
        for a,b in zip(q,q[1:]):
            z=dec(reduce(tuple(x+y for x,y in zip(z,edge[a,b]))),p)
            V.append((b,z))
        return V
    B=[(P[0][0],O)]
    for q in P[:3]:
        assert q[0]==B[0][0]
        B.append(trace(q,O)[-1])
    V=B[:]
    for (u,v),q in zip(K,P):
        assert q[0]==B[u][0]
        R=trace(q,B[u][1])
        assert R[-1]==B[v]
        V+=R[1:-1]
    assert len(V)==6*e-2 and len(set(V))==len(V)
assert {h for p,h in S if p==3}==E[3]
D=E[2]-{h for p,h in S if p==2}
assert len(D)==3 and (2,1) in S
print(dict(charts=dict(stats),p2_missing=sorted(D)))
