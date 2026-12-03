#!/usr/bin/env python3
"""Exact local shear certificates in three ladder cores; standard library only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd
from pathlib import Path
import json
import runpy

D=Path(__file__).resolve().parent
C=json.loads((D/"charts.json").read_text())
P=next(p for p in [D.parent/"erdos-gyarfas-modular-sign-unipotent"/"verify.py",D.parent/"modular-sign-unipotent"/"verify.py"] if p.is_file())
# Share the already checked integer affine group law and affine-root analysis,
# not the paths, graph frame, arithmetic residues, or shape certificates.
COMMON=runpy.run_path(str(P))
ID,mul,inv,exceptional,works,primes=(COMMON[k] for k in ("ID","mul","inv","exceptional","works","primes"))
SH={
"theta":([0,2,3,1,0],[0,4,5,1,0],(3,1),(5,1)),
"b1":([0,1,2,3,0],[0,4,5,6,7,4,0],(3,0),(7,4)),
"b2":([0,1,2,3,0],[0,8,4,5,6,7,4,8,0],(3,0),(7,4))
}

def frame(shape,mode,t):
    X,Y,ex,ey=SH[shape]
    A={}
    def edge(a,b,g):A[a,b]=g;A[b,a]=inv(g)
    for w in (X,Y):
        for a,b in zip(w,w[1:]):edge(a,b,ID)
    edge(*ex,(0,0,0,1,0 if mode else 1,0))
    edge(*ey,(0,0,1,t,1 if mode else 0,0 if mode else 1))
    return A

def trace(shape,w):
    X,Y,_,_=SH[shape]
    P={0:X,1:Y,3:X[::-1],4:Y[::-1]}
    a,b=w
    for z in w:
        assert all(x in P for x in z)
        assert z.count(0)==z.count(3) and z.count(1)==z.count(4)
    neg=lambda z:[(x+3)%6 for x in z[::-1]]
    L=[0]
    for k in a+b+neg(a)+neg(b):
        for x in P[k][1:]:
            if len(L)>=2 and L[-2]==x:L.pop()
            else:L.append(x)
    while len(L)>=4 and L[1]==L[-2]:L=L[1:-1]
    assert L[0]==L[-1] and len(L)-1 in (32,64,128,256)
    return L

def diff(shape,mode,t,w):
    A=frame(shape,mode,t)
    B=defaultdict(list);g=ID
    L=trace(shape,w)
    for a,b in zip(L,L[1:]):B[a,g[3]].append(g);g=mul(g,A[a,b])
    assert g==ID
    return [tuple(x-y for x,y in zip(a,b)) for R in B.values() for a,b in combinations(R,2)]

expect=set(product(SH,range(2),range(2)))
assert {(a["shape"],a["mode"],a["t"])for a in C["large"]}==expect
for a in C["large"]:
    shape,mode,t=(a[k] for k in ("shape","mode","t"))
    profiles=[]
    for w in a["words"]:
        Y=set();Z=set()
        for x,z,y,_,u,v in diff(shape,mode,t,w):
            if y:Y.add(abs(y))
            else:
                assert (x,z,u,v)!=(0,0,0,0)
                Z.add(((u,v),(x,z)))
        profiles.append((len(trace(shape,w))-1,Y,Z))
    (A,P),(B,Q)=[exceptional(mode,Y,Z) for _,Y,Z in profiles]
    assert not A&B
    R=P|Q
    for x,y in product(A,B):R|=primes(x.numerator*y.denominator-y.numerator*x.denominator)
    miss=[(p,v) for p in sorted(R) for v in (range(p) if not mode else [0])
          if not any(works(L,p,v) for L in profiles)]
    assert all(p==3 for p,v in miss)

E={(h,m,t,s,n,c) for h,m,t in expect for s in (range(3) if not m else [0])
   for n,c in [(3,0),(9,0),(9,1),(9,2),(27,0)]}
S=set()
max_top=0
for a in C["three"]:
    h,m,t,s,n,c=(a[k] for k in ("shape","mode","t","s","order","coef"))
    k=h,m,t,s,n,c
    assert k in E and k not in S
    S.add(k)
    D=diff(h,m,t,a["w"])
    cs=[c]
    if n==27:
        top=max(abs(y) for x,z,y,_,u,v in D)
        max_top=max(max_top,top)
        assert top<9
        cs=[0,1,2]
    for c in cs:
        assert all((u+v*s)%3 or ((y+c*(n//3)*(x+z*s))%n if c else (y%n or (x+z*s)%3)) for x,z,y,_,u,v in D)
assert E-S=={("theta",1,0,0,3,0)}

row=C["uniform"]
assert tuple(row[k] for k in ("shape","mode","t","s","order","coef"))==next(iter(E-S))
A=frame("theta",1,0)
pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
L=row["paths"]
assert len(L)==6 and all(len(x)==33 for x in L)
def follow(P,g):
    R=[g]
    for a,b in zip(P,P[1:]):R.append(mul(R[-1],A[a,b]))
    return R
def norm(g):return tuple(x%3 for x in g)
B=[(L[0][0],ID)]
for P in L[:3]:
    assert P[0]==B[0][0]
    B.append((P[-1],follow(P,ID)[-1]))
V=[(a,norm(g)) for a,g in B]
for P,(u,v) in zip(L,pairs):
    assert P[0]==B[u][0] and P[-1]==B[v][0]
    T=follow(P,B[u][1])
    assert norm(T[-1])==norm(B[v][1])
    V.extend((x,norm(g)) for x,g in zip(P[1:-1],T[1:-1]))
assert len(V)==190 and len(set(V))==190
print(dict(shapes=3,large_profiles=len(expect),large_words=2*len(expect),
           prime_three_direct=len(S),unbounded_top_difference=max_top,
           uniform_scale=32,uniform_vertices=len(V)))
