#!/usr/bin/env python3
"""Independent proof replay over integral and finite fields."""
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from math import gcd
import warnings
import sympy as s
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings("ignore",category=SymPyDeprecationWarning)

x=s.symbols("x")
PATHS=((0,2,1,0),(0,3,1,0),(0,1,2,0),(0,1,3,0))
EXPECTED={(m,u,t) for m in range(2,16) for u in range(1,m) if m%u==0
          for t in range(m) if gcd(gcd(u,t),m)==1}
MISSING={(m,u,t) for m,u,t in EXPECTED if m<=4} | {(6,1,1)}

@lru_cache(None)
def cy(m):return s.Poly(s.cyclotomic_poly(m,x),x)

def draw(U,V):
    for w in [U,V]:
        assert w and all(0<=k<4 for k in w)
        assert w.count(0)==w.count(2) and w.count(1)==w.count(3)
    inv=lambda a:[z^2 for z in reversed(a)]
    R=[0]
    for g in U+V+inv(U)+inv(V):
        for z in PATHS[g][1:]:
            if len(R)>=2 and R[-2]==z:R.pop()
            else:R.append(z)
    while len(R)>=4 and R[1]==R[-2]:R=R[1:-1]
    assert R[0]==R[-1] and len(R)-1 in (32,64,128)
    return R

def polynomials(m,u,t,row):
    R=draw(row["x"],row["y"])
    F=[0]*m
    H=[]
    k=0
    for a,b in zip(R,R[1:]):
        H.append((a,k,F[:]))
        assert {a,b} in ({0,1},{0,2},{1,2},{0,3},{1,3})
        if (a,b)==(2,1):k=(k+u)%m
        if (a,b)==(1,2):k=(k-u)%m
        if (a,b)==(3,1):
            F[k]+=1
            k=(k+t)%m
        if (a,b)==(1,3):
            k=(k-t)%m
            F[k]-=1
    assert k==0 and not any(F)
    Q=set()
    for (a,k,F),(b,l,G) in combinations(H,2):
        if a==b and k==l:
            P=tuple(c-d for c,d in zip(F,G))
            assert any(P)
            # Sign is immaterial for roots. Eliminate repeated literal checks.
            if next(c for c in P if c)<0:P=tuple(-c for c in P)
            Q.add(P)
    return Q

@lru_cache(None)
def bad(m,P):
    C=cy(m)
    p=s.Poly.from_list(P[::-1],x)
    R=int(C.resultant(p))
    assert R
    A=set()
    for ell in s.factorint(abs(R)):
        if ell==2 or m%ell==0:continue
        G=s.gcd(C.set_modulus(ell),p.set_modulus(ell))
        for f,_ in G.factor_list()[1]:
            A.add((int(ell),tuple(int(z) for z in f.monic().all_coeffs())))
    return A

def invert(q):
    p,c=q
    f=s.Poly.from_list(list(c)[::-1],x,modulus=p)
    return p,tuple(int(z) for z in f.monic().all_coeffs())

charts=json.loads(Path(__file__).with_name("charts.json").read_text())
seen=set()
special=[]
n=0
for a in charts:
    m,u,t=(a[k] for k in ("m","u","t"))
    assert (m,u,t) not in seen
    seen.add((m,u,t))
    I=None
    assert a["rows"]
    for row in a["rows"]:
        ps=polynomials(m,u,t,row)
        B=set().union(*(bad(m,P) for P in ps))
        I=B if I is None else B&I
        n+=1
    if I:
        assert I.isdisjoint({invert(q) for q in I})
        special.append((m,u,t,sorted(I)))
assert seen==EXPECTED-MISSING
assert special==[(10,1,1,[(11,(1,3))])]
print({"profiles":len(seen),"charts":n,"simultaneousInversion":special,"uncovered":sorted(MISSING)})
