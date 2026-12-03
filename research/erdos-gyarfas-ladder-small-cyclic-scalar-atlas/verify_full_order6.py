#!/usr/bin/env python3
"""Exact finite replay for the full four-square marker at (m,p)=(6,7)."""
from itertools import combinations, product
from pathlib import Path
from math import gcd
import json
from verify import DATA, check_uniform

Y=json.loads(Path(__file__).with_name("full-order6.json").read_text())
K=[pow(3,i,7) for i in range(6)]
ALL=list(product(range(7),range(6)))
I=(0,0)
def mul(x,y):
    b,j=x;c,k=y
    return ((b+K[j]*c)%7,(j+k)%6)
def inv(x):
    b,j=x;k=(-j)%6
    return (-K[k]*b%7,k)
def commute(x,y):return mul(x,y)==mul(y,x)

residue={(k,u,t,r) for k,m,u,t,p,r in DATA['residual'] if m==6 and p==7}
def shape(d):return ("", "theta", "b1", "b2")[d]
small=set()
for w in Y["small"]:
    k,n,r,t=(w[j] for j in ("shape","q","x","t"))
    assert n in (2,3) and w["p"]==7
    check_uniform(k,n,1,t,7,1,r,w)
    small.add((k,n,r,t))
assert len(small)==len(Y["small"])

def normal(d,X,Y):
    a,b=X[1],Y[1]
    if not a:return False
    u=gcd(a,6)
    n=6//gcd(u,b)
    if n==6:
        return any((h*u)%6==a and (shape(d),u,h*b%6,K[h]) not in residue for h in (1,5))
    if n not in (2,3) or 6//u!=n:return False
    return any(a*t%6==b and (shape(d),n,K[a],t) in small for t in range(n))

def pair(d,X,Y):
    if commute(X,Y):return False
    if d==1:
        C=((X,inv(Y)),(inv(X),Y))
    else:
        C=product((X,inv(X)),(Y,inv(Y)))
    return any(normal(d,a,b) or normal(d,b,a) for a,b in C)
PAIR={(d,X,Y):pair(d,X,Y) for d in (1,2,3) for X,Y in product(ALL,repeat=2)}

def norm(A):
    k=next(i for i in range(4) if A[i][1])
    j=next(i for i in range(4) if not commute(A[k],A[i]))
    b,a=A[k];d,c=A[j]
    shift=(-b*pow(1-K[a],-1,7))%7
    scale=pow(d+(1-K[c])*shift,-1,7)
    return tuple(((z+(1-K[t])*shift)*scale%7,t) for z,t in A)

def code(A):return tuple(6*b+a for b,a in A)
R=set()
candidates=0
for k,j in product(range(4),repeat=2):
    if k==j:continue
    for a,b in product(range(1,6),range(6)):
        zero=(0,a)
        first=(1,b)
        for V in product(ALL,repeat=2):
            P=iter(V)
            A=tuple(zero if i==k else first if i==j else next(P) for i in range(4))
            if any(t for _,t in A[:k]) or any(not commute(zero,X) for X in A[:j]):continue
            if gcd(6,*(t for _,t in A))!=1:continue
            B=norm(tuple(inv(X) for X in A[::-1]))
            if code(A)>code(B):continue
            candidates+=1
            if not any(PAIR[j-i,A[i],A[j]] for i,j in combinations(range(4),2)):
                R.add(code(A))

def verify(w):
    P=[divmod(z,6) for z in w["C"]]
    E={}
    def put(a,b,g):
        E[a,b]=g;E[b,a]=inv(g)
    for i in range(5):put(i,5+i,I)
    for i in range(4):
        put(i,i+1,I)
        put(5+i,6+i,P[i])
    ell=w["ell"]
    assert ell in (8,16,32) and len(w["paths"])==6
    B={0:(w["paths"][0][0],I)}
    occupied={B[0]}
    for (a,b),Q in zip(combinations(range(4),2),w["paths"]):
        assert len(Q)==ell+1 and Q[0]==B[a][0]
        g=B[a][1]; S=[B[a]]
        for u,v in zip(Q,Q[1:]):
            g=mul(g,E[u,v])
            S.append((v,g))
        if b in B:assert S[-1]==B[b]
        else:
            assert S[-1] not in occupied
            B[b]=S[-1];occupied.add(S[-1])
        P0=set(S[1:-1])
        assert len(P0)==ell-1 and not P0&occupied
        occupied.update(P0)
    assert len(occupied)==4+6*(ell-1)

F={tuple(w["C"]):w for w in Y["full"]}
assert len(F)==len(Y["full"]) and set(F)==R and len(R)==222
for row in F.values():verify(row)
print(f"{candidates} normalized reflection representatives; {len(R)} full-marker uniform subdivisions")
