#!/usr/bin/env python3
"""Exact chart, monodromy-word, and finite-exception replay; standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path

DATA = json.loads(Path(__file__).with_name("charts.json").read_text())
E = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
PATH = [[0,2,1,0],[0,3,1,0],[0,2,3,0]]
PATH += [v[::-1] for v in PATH]
Z = (0,0)
ONE = (1,0)
R = (0,1)

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def sub(a,b): return add(a,neg(b))
def mul(a,b,q):
    x,y = a
    z,w = b
    return (x*z-y*w,x*w+y*z-(y*w if q==3 else 0))
def norm(a,q):
    x,y=a
    return x*x+y*y-(x*y if q==3 else 0)
def inv(a,q):
    x,y = a
    n = norm(a,q)
    return (F(x-y if q==3 else x,n),F(-y,n))
def rot(a,k,q):
    while k:
        a=mul(a,R,q)
        k-=1
    return a
def primefactors(n):
    n=abs(n)
    assert n
    out=set()
    p=2
    while p*p<=n:
        if n%p==0:
            out.add(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.add(n)
    return out
def allowed_primes(n,q):
    return {p for p in primefactors(n) if p!=2 and q%p}

def group(q,t,j,d,C,generic=False):
    o=(Z,Z) if generic else (Z,)
    def m(uv,vw):
        a,k=uv
        b,l=vw
        return (tuple(add(x,rot(y,k,q)) for x,y in zip(a,b)),(k+l)%q)
    def i(g):
        a,k=g
        l=(-k)%q
        return (tuple(rot(neg(x),l,q) for x in a),l)
    X=o,1
    Y=((d,0),Z) if generic else ((d,0),)
    T=(Z,ONE) if generic else (C,)
    gains=[(o,0)]*3+[i(X),i((Y,t)),(T,j)]
    ed={}
    for k,(a,b) in enumerate(E):
        ed[a,b]=gains[k]
        ed[b,a]=i(gains[k])
    return (o,0),lambda g,a,b:m(g,ed[a,b])

def shadow(words):
    u,v=words
    for w in words:
        assert w and all(isinstance(k,int) and 0<=k<6 for k in w)
        assert all(w.count(k)==w.count(k+3) for k in range(3))
    iv=lambda w:[(x+3)%6 for x in w[::-1]]
    P=[0]
    for x in u+v+iv(u)+iv(v):
        for j in PATH[x][1:]:
            if len(P)>=2 and j==P[-2]:
                P.pop()
            else:P.append(j)
    while len(P)>=4 and P[1]==P[-2]:
        P=P[1:-1]
    assert P[0]==P[-1] and len(P)-1 in (16,32,64,128,256)
    return P

def read_geometry(q,t,j,d,C,row,generic=False):
    ident,step=group(q,t,j,d,C,generic)
    def follow(P,start):
        H=[start]
        for a,b in zip(P,P[1:]):H.append(step(H[-1],a,b))
        return H
    A=[]
    equal=[]
    if "word" in row:
        assert not generic
        P=shadow(row["word"])
        G=follow(P,ident)
        equal=[(G[-1],ident)]
        A=list(zip(P[:-1],G[:-1]))
    else:
        P=row["paths"]
        assert len(P)==6 and len({len(v) for v in P})==1
        assert len(P[0])-1 in (2,4,8,16,32)
        br=[(P[0][0],ident)]
        for V in P[:3]:
            assert V[0]==br[0][0]
            br.append((V[-1],follow(V,ident)[-1]))
        A=br[:]
        for (u,v),V in zip(E,P):
            assert V[0]==br[u][0] and V[-1]==br[v][0]
            G=follow(V,br[u][1])
            equal.append((G[-1],br[v][1]))
            A.extend(zip(V[1:-1],G[1:-1]))
    for g,h in equal:assert g[1]==h[1]
    diffs=set()
    for (v,g),(w,h) in combinations(A,2):
        if v==w and g[1]==h[1]:
            b=tuple(sub(a,c) for a,c in zip(g[0],h[0]))
            diffs.add(b)
    return [tuple(sub(a,b) for a,b in zip(g[0],h[0])) for g,h in equal],diffs

def ratroot(a,b,q):
    return mul(neg(a),inv(b,q),q) if b!=Z else None

def field(q,p,r):
    if r[1]==0:
        modulus=lambda a:((a[0]+a[1]*r[0])%p,)
        M=lambda a,b:(a[0]*b[0]%p,)
        I=lambda a:(pow(a[0],p-2,p),)
    else:
        modulus=lambda a:tuple((z+y)%p for z,y in zip((a[0],0),mul((a[1],0),r,q)))
        M=lambda a,b:tuple(x%p for x in mul(a,b,q))
        def I(a):
            N=norm(a,q)%p
            assert N
            x,y=a
            return tuple(v*pow(N,p-2,p)%p for v in (x-y if q==3 else x,-y))
    return modulus,M,I

def roots(q,p):
    d=3 if q==3 else 2
    A=[(x,0) for x in range(1,p) if pow(x,q,p)==1 and pow(x,q//d,p)!=1]
    if A:return A
    return [R,(-1,-1) if q==3 else (0,-1)]

def finite_bad(L,p,q,r):
    v,M,I=field(q,p,r)
    bad=set()
    for a,b in L:
        a,b=v(a),v(b)
        if any(b):bad.add(M(neg(a),I(b)))
        elif not any(a):return None
    return bad

for q_str,data in DATA.items():
    q=int(q_str)
    G={}
    for t,j,charts in data["generic"]:
        assert (t,j) not in G and charts
        G[t,j]=[]
        for paths in charts:
            equal,diffs=read_geometry(q,t,j,1,Z,{"paths":paths},True)
            assert all(a==b==Z for a,b in equal)
            assert all(a!=Z or b!=Z for a,b in diffs)
            G[t,j].append(diffs)
    assert set(G)==set(product(range(q),repeat=2))
    S={}
    for row in data["special"]:
        t,j,d,a=(row[k] for k in ("t","j","d","nums"))
        assert d>0 and gcd(gcd(d,a[0]),a[1])==1
        k=t,j,tuple(F(x,d) for x in a)
        assert k not in S
        eq,df=read_geometry(q,t,j,d,tuple(a),row)
        assert all(x==Z for x, in eq)
        assert all(x!=Z for x, in df)
        S[k]=(d,a,[x for x, in df])
    EXPECT=set()
    r_count=0
    for (t,j),charts in G.items():
        A=set.union(*(set(L) for L in charts))
        RootSets=[{ratroot(a,b,q) for a,b in L if b!=Z} for L in charts]
        C=set.intersection(*RootSets)
        r_count+=len(C)
        small={c:S[t,j,c] for c in C}
        assert {c for u,v,c in S if (u,v)==(t,j)}==C
        P=set()
        for a,b in A:
            P.update(allowed_primes(norm(a if b==Z else b,q),q))
        for a,b in charts[0]:
            if b==Z:continue
            for c,d in A:
                if d==Z:continue
                ad_bc=sub(mul(a,d,q),mul(b,c,q))
                if ad_bc!=Z:P.update(allowed_primes(norm(ad_bc,q),q))
        for d,a,df in small.values():
            P.update(allowed_primes(d,q))
            for x in df:P.update(allowed_primes(norm(x,q),q))
        for p in P:
            for r in roots(q,p):
                B=None
                for L in charts:
                    C=finite_bad(L,p,q,r)
                    if C is not None:B=C if B is None else B&C
                    if B==set():break
                if B==set():continue
                v,_,_=field(q,p,r)
                if B is None:
                    B=set(product(range(p),repeat=len(v(Z))))
                for d,a,df in small.values():
                    if d%p and all(any(v(x)) for x in df):
                        c=tuple(x*pow(d,p-2,p)%p for x in v(a))
                        B.discard(c)
                EXPECT.update((p,r,t,j,c) for c in B)
    actual=set()
    for row in data["finite"]:
        t,j,p,r,C=(row[k] for k in ("t","j","p","r","C"))
        r,C=tuple(r),tuple(C)
        k=p,r,t,j,C
        assert k not in actual and k in EXPECT
        actual.add(k)
        v,_,_=field(q,p,r)
        if len(C)==1:C=(C[0],0)
        elif r!=R:C=(C[0]-C[1] if q==3 else C[0],-C[1])
        eq,df=read_geometry(q,t,j,1,C,row)
        assert all(not any(v(x)) for x, in eq),k
        assert all(any(v(x)) for x, in df),k
    assert actual==EXPECT
    print(dict(order=q,profiles=len(G),symbolic=sum(map(len,G.values())),
               rational=r_count,rational_direct=sum("word" in a for a in data["special"]),
               finite=len(actual),finite_direct=sum("word" in a for a in data["finite"]),
               residual_primes=dict(Counter(x[0] for x in actual))))
