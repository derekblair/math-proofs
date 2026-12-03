#!/usr/bin/env python3
"""Uniformly subdivided tetrahedra in elementary-abelian rank-three markers."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json

E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
C=json.loads(Path(__file__).with_name("charts.json").read_text())

def check(paths,p=None):
    assert len(paths)==6 and all(len(P)==9 for P in paths)
    V=[(0,0,0)]*3+[(1,0,0),(0,1,0),(0,0,1)]
    def add(a,b,k):
        z=tuple(x+k*y for x,y in zip(a,b))
        return z if p is None else tuple(x%p for x in z)
    def follow(P,z):
        A=[(P[0],z)]
        for a,b in zip(P,P[1:]):
            u,v=sorted((a,b))
            i=E.index((u,v))
            z=add(z,V[i],1 if a<b else -1)
            A.append((b,z))
        return A
    B=[(paths[0][0],(0,0,0))]
    for P in paths[:3]:
        assert P[0]==B[0][0]
        B.append(follow(P,B[0][1])[-1])
    A=B[:]
    for (a,b),P in zip(E,paths):
        assert P[0]==B[a][0]
        T=follow(P,B[a][1])
        assert T[-1]==B[b]
        A+=T[1:-1]
    assert len(A)==46 and len(set(A))==46
    if p is None:
        D={gcd(gcd(x[0]-y[0],x[1]-y[1]),x[2]-y[2]) for (u,x),(v,y) in combinations(A,2) if u==v}
        assert D=={1,2,3}
        return sorted(D)
    return len(A)

print({"integral_difference_gcds":check(C["integral"]),"mod3_vertices":check(C["mod3"],3)})
