#!/usr/bin/env python3
"""Exact signed affine shape compression through the relation code."""
from itertools import combinations, product
from pathlib import Path
import sys
src=Path(__file__).with_name('rank-eight-d160-w15-size9-scalar-screen.py').read_text()
exec(src.split('for r in ((6,) if')[0])
r=int(sys.argv[1]);k=int(sys.argv[2])
assert r in (5,6,7) and 0<=k<=15
d=8-r;N=1<<r;basis=(0,*(1<<j for j in range(r)))
def matrices(d):
    for columns in product(range(1,1<<d),repeat=d):
        words=[0]
        for y in columns:words += [x^y for x in words]
        if len(set(words))==1<<d:yield tuple(words)
G=tuple(matrices(d))
assert len(G)=={1:1,2:6,3:168}[d]
sigcache={}
def canon(colors,b):
    cnt=tuple(colors.count(i) for i in range(1<<d))
    key=cnt,b
    if key in sigcache:return sigcache[key]
    best=None
    for M in G:
        a=[0]*(1<<d)
        for i,n in enumerate(cnt):a[M[i]]=n
        u=tuple(a)+(M[b],)
        if best is None or u<best[0]:best=(u,M)
    sigcache[key]=best
    return best
Sbank={}
raw=0
for E in combinations([x for x in range(N) if x not in basis],d):
    col=[sum(int(not(e.bit_count()%2))<<i for i,e in enumerate(E))]
    col += [sum((e>>j&1)<<i for i,e in enumerate(E)) for j in range(r)]
    col += [1<<i for i in range(d)]
    for S in product((-1,1),repeat=d):
        raw+=1
        b=sum((g<0)<<i for i,g in enumerate(S))
        key,M=canon(col,b)
        cells=tuple(sorted(range(9),key=lambda i:M[col[i]]))
        pts=basis+E;sig=(1,)*(r+1)+S
        if key not in Sbank:Sbank[key]=(E,S,pts,sig,cells);continue
        _,__,Q,tau,image=Sbank[key]
        perm=dict(zip(cells,image))
        start=Q[perm[0]];L=[Q[perm[i+1]]^start for i in range(r)]
        span={0}
        for ell in L:
            assert ell not in span
            span |= {u^ell for u in span}
        s0=sig[0]*tau[perm[0]]
        sr=[sig[i+1]*tau[perm[i+1]]*s0 for i in range(r)]
        for i,x in enumerate(pts):
            rx=start;sg=s0
            for j in range(r):
                if x>>j&1:rx^=L[j];sg*=sr[j]
            assert rx==Q[perm[i]] and sg*sig[i]==tau[perm[i]]
print(f"rank={r}, raw={raw}, exact signed affine classes={len(Sbank)}",file=sys.stderr)
for E,S,pts,sig,idx in Sbank.values():
    a=[(((-1)**r*(r+1-2*x.bit_count()+sum(s*chi(x,e) for e,s in zip(E,S)))+1)%3)-1 for x in range(N)]
    w=(128//N)*sum(bool(x) for x in a)
    A=[(128//N)*t for t in H(a)]+[0]*(128-N)
    if w%2!=k%2:continue
    if r==7:
        xr=0
        for x,s in enumerate(a):
            if s:xr^=x
        for c in (0,1):
            if all(any((z:=2*t-6*(k-2*n)) in (12,-4,-20,-36) or -z in (12,-4,-20,-36) for n in range(c^((xr&y).bit_count()&1),k+1,2)) for y,t in enumerate(A)):
                print(r,k,w,"full",*E,*S,0,0);break
        continue
    if k<6 or k%2:continue
    if r==6 and hit(k,halfxor(k,A)):print(r,k,w,"half",*E,*S,0,0)
    vs=tuple(flag_vectors(r,E)) if r==6 else (0,)
    for v,b,f in phase_flags(k,A,vs,N):
        if hit(k,constxor(k,A,f)):print(r,k,w,"flag",*E,*S,b,v)
