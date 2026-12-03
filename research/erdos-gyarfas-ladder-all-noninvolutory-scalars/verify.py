#!/usr/bin/env python3
"""Replay the large joint cyclic angle orders with two bounded individual orders."""
from pathlib import Path
from math import gcd,lcm
from functools import lru_cache
from itertools import combinations
import json
import sympy as s

base={
 "theta": ((0,2,3,1,0),(0,4,5,1,0),(3,1),(5,1)),
 "b1": ((0,1,2,3,0),(0,4,5,6,7,4,0),(3,0),(7,4)),
 "b2": ((0,1,2,3,0),(0,8,4,5,6,7,4,8,0),(3,0),(7,4))}
ROOT=Path(__file__).resolve().parent
Z=s.Symbol('x')
@lru_cache(None)
def cyclo(m): return s.Poly(s.cyclotomic_poly(m,Z),Z)
@lru_cache(maxsize=160000)
def reduce(m,V):
    P=s.Poly.from_list(V[::-1],Z).rem(cyclo(m))
    if P.LC()<0:P=-P
    return P
@lru_cache(maxsize=100000)
def res(m,P):
    R=abs(int(cyclo(m).resultant(P)))
    assert R
    while (g:=gcd(R,2*m))>1:R//=g
    return R

def verify_chart(kind,m,u,t,row):
    X,Y,g,h=base[kind]
    W=(X,Y,X[::-1],Y[::-1])
    U,V=(row[k] for k in ('x','y'))
    for w in U,V:
        assert w and set(w)<=set(range(4))
        assert w.count(0)==w.count(2) and w.count(1)==w.count(3)
    inv=lambda a:[i^2 for i in a[::-1]]
    walk=[0]
    for k in U+V+inv(U)+inv(V):
        for v in W[k][1:]:
            if len(walk)>1 and walk[-2]==v:walk.pop()
            else:walk.append(v)
    while len(walk)>=4 and walk[1]==walk[-2]:walk=walk[1:-1]
    n=len(walk)-1
    assert walk[0]==walk[-1] and n>0 and (n&(n-1))==0
    S={}
    angle=0;f=[0]*m
    for a,b in zip(walk,walk[1:]):
        S.setdefault((a,angle),[]).append(tuple(f))
        edge=(a,b)
        if edge==g:angle=(angle+u)%m
        if edge==g[::-1]:angle=(angle-u)%m
        if edge==h:
            f[angle]+=1;angle=(angle+t)%m
        if edge==h[::-1]:
            angle=(angle-t)%m;f[angle]-=1
    assert angle==0 and not any(f)
    F=set()
    for T in S.values():
        for a,b in combinations(T,2):
            D=tuple(v-w for v,w in zip(a,b))
            sg=next((1 if z>0 else -1 for z in D if z),0)
            assert sg
            A=tuple(sg*d for d in D)
            A=min(A[i:]+A[:i] for i in range(m))
            F.add(reduce(m,A))
    D={H:res(m,H) for H in F}
    return (lcm(*D.values()),D)

M={lcm(a,b) for a in range(2,16) for b in range(2,16) if lcm(a,b)>=16}
J={(m,u,t) for m in M for u in range(1,m) if m%u==0 and m//u<=15 for t in range(m) if gcd(m,u,t)==1 and m//gcd(m,t)<=15}
assert len(M)==47 and len(J)==788 and max(M)==210
for k in base:
    C=[a for f in sorted(ROOT.glob(k+'-*.json')) for a in json.loads(f.read_text())]
    assert len(C)==len(J) and {(a['m'],a['u'],a['t'])for a in C}==J
    total=0
    for row in C:
        m,u,t=(row[z] for z in ('m','u','t'))
        A=[verify_chart(k,m,u,t,w) for w in row['rows']]
        assert A
        for p in s.factorint(gcd(*(h for h,_ in A))):
            B=cyclo(m).set_modulus(p)
            all_roots=[]
            for h,V in A:
                D=set()
                for F,r in V.items():
                    if r%p:continue
                    b=s.gcd(B,F.set_modulus(p))
                    D.update(tuple(f.monic().all_coeffs()) for f,_ in b.factor_list()[1])
                all_roots.append(D)
            assert not set.intersection(*all_roots), (k,m,u,t,p)
        total+=len(A)
    print(k,len(C),total,flush=True)
