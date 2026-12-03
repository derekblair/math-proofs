#!/usr/bin/env python3
"""Exact two-word chart check for modular sign-unipotent affine markers."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import gcd
from pathlib import Path

E={0:[0,2,1,0],1:[0,3,1,0],3:[0,1,2,0],4:[0,1,3,0]}
ID=(0,0,0,0,0,0)
DATA=json.loads(Path(__file__).with_name("words.json").read_text())

def primes(n):
    n=abs(n)
    if not n:return set()
    P=set()
    k=2
    while k*k<=n:
        if n%k==0:
            P.add(k)
            while n%k==0:n//=k
        k+=1
    if n>1:P.add(n)
    return P-{2}

def mul(g,h):
    x,z,y,e,u,v=g
    b,c,s,f,l,m=h
    k=-1 if e else 1
    return (x+k*(b+u*s),z+k*(c+v*s),y+k*s,e^f,u+l,v+m)

def inv(g):
    x,z,y,e,u,v=g
    k=1 if e else -1
    return (k*(x-u*y),k*(z-v*y),k*y,e,-u,-v)

def walk(a,b):
    for v in (a,b):
        assert all(x in E for x in v)
        assert v.count(0)==v.count(3) and v.count(1)==v.count(4)
    neg=lambda v:[(x+3)%6 for x in v[::-1]]
    L=[0]
    for k in a+b+neg(a)+neg(b):
        for x in E[k][1:]:
            if len(L)>=2 and L[-2]==x:L.pop()
            else:L.append(x)
    while len(L)>=4 and L[1]==L[-2]:L=L[1:-1]
    assert L[0]==L[-1] and len(L)-1 in (32,64,128)
    return L

def profile(mode,t,words):
    A={}
    def edge(a,b,g):
        A[a,b]=g
        A[b,a]=inv(g)
    for i in [1,2,3]:edge(0,i,ID)
    edge(2,1,(0,0,0,1,0 if mode else 1,0))
    edge(3,1,(0,0,1,t,1 if mode else 0,0 if mode else 1))
    B=defaultdict(list)
    h=ID
    L=walk(*words)
    Y=set()
    Z=set()
    for a,b in zip(L,L[1:]):
        for g in B[a,h[3]]:
            x,z,y,_,u,v=(x-y for x,y in zip(h,g))
            if y:
                Y.add(abs(y))
            else:
                assert (x,z,u,v)!=(0,0,0,0)
                Z.add(((u,v),(x,z)))
        B[a,h[3]].append(h)
        h=mul(h,A[a,b])
    assert h==ID
    return len(L)-1,Y,Z

def exceptional(mode,Y,Z):
    P=set()
    R=set()
    for y in Y:P|=primes(y)
    for u,z in Z:
        if mode:
            assert not u[1] and not z[1]
            P|=primes(gcd(u[0],z[0]))
        else:
            d=u[0]*z[1]-u[1]*z[0]
            if d:
                P|=primes(d)
            else:
                a,b=u if any(u) else z
                if b:
                    R.add(F(-a,b))
                    P|=primes(b)|primes(gcd(a,b))
                else:
                    P|=primes(a)
    return R,P

def works(profile,p,s):
    _,Y,Z=profile
    return all(y%p for y in Y) and all((a+b*s)%p or (c+d*s)%p for (a,b),(c,d) in Z)

assert [(r["mode"],r["t"]) for r in DATA]==[(0,0),(0,1),(1,0),(1,1)]
for a in DATA:
    mode,t=a["mode"],a["t"]
    Q=[profile(mode,t,w) for w in a["words"]]
    assert len(Q)==2
    (A,P),(B,C)=[exceptional(mode,Y,Z) for _,Y,Z in Q]
    assert A.isdisjoint(B)
    V=P|C
    for x,y in product(A,B):V|=primes(x.numerator*y.denominator-y.numerator*x.denominator)
    missed=[(p,s) for p in sorted(V) for s in (range(p) if not mode else [0]) if not any(works(r,p,s) for r in Q)]
    assert all(p==3 for p,s in missed)
    print(dict(mode=mode,sign_of_second=(-1)**t,lengths=[r[0] for r in Q],exceptional_primes=sorted(V),omitted=missed))
