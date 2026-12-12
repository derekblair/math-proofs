#!/usr/bin/env python3
"""Literal ideal DP / ordered-simplex gap replay for actual unilateral triples."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from random import Random
from functools import lru_cache
from pathlib import Path
import importlib.util

path=Path(__file__).with_name('balance-unilateral-pin-medium-verify.py')
spec=importlib.util.spec_from_file_location('vfy',path);fv=importlib.util.module_from_spec(spec)
spec.loader.exec_module(fv)
r=Random(81229);T=tuple(range(3));EP=tuple(permutations(T,2));P=tuple(combinations(T,2))
def run(q,om,D,U,N):
    n=len(q); marker=2
    # Remove the first two designated vertices, keep a generic third slot.
    marked=(marker,*D,*U,*N)
    R={i:(q[i]&~3) for i in marked}
    for d in D:R[marker]|=1<<d
    for u in U:R[u]|=1<<marker
    v={name:0 for name in fv.N}; words=0
    def add(w):
        nonlocal words
        words+=1
        at={i:k+1 for k,i in enumerate(w)}
        last=max((at[d] for d in D),default=0)
        bs=set(range(last,at[marker]))
        gs={i:set(range(max((at[d] for d in D if i not in om[d]),default=0),last)) for i in T}
        def dot(I,J):
            return len(I)*len(J)+len(I&J)
        def half(I):return dot(I,I)//2
        v['c']+=half(bs)
        for i in T:
            v[f'l{i}']+=dot(bs,gs[i])
            v[f'a{i}']+=half(gs[i])
        for i,j in P:
            hp=gs[i]&gs[j]
            v[f'p{i}{j}']+=dot(bs,hp);v[f'k{i}{j}']+=half(hp)
        for i,j in EP:
            h=gs[i]&gs[j]
            v[f'd{i}{j}']+=dot(gs[i],h)-half(h)
            if gs[j]:v[f'g{i}{j}']+=half(gs[i]-h)
            if len(gs[i])>len(gs[j]):v[f's{i}{j}']+=half(h)
    def go(mask,w):
        if len(w)==len(marked):add(w);return
        for i in marked:
            if not mask>>i&1 and not R[i]&~mask:go(mask|1<<i,w+[i])
    go(0,[])
    def count(z):
        @lru_cache(None)
        def e(m):
            if m==(1<<n)-1:return 1
            return sum(e(m|1<<i)for i,b in enumerate(z) if not(m>>i&1) and not(b&~m))
        return e(0)
    def evalrow(row):return sum(x*v[k] for x,k in zip(row,fv.N))
    Z=evalrow(fv.Z)
    assert Z==count(q)
    for w in permutations(T):
        t=q[:]
        for i,j in zip(w,w[1:]):t[j]|=1<<i
        assert evalrow(fv.W[w[:2]])==count(t)
    t=q[:]
    for d in D:t[2]|=1<<d
    assert Z-count(t)==evalrow(fv.PIN)
    assert all(evalrow(x)<=0 for x in fv.literal)
    assert all(evalrow(x)**2<=4*evalrow(y)*evalrow(z) for x,y,z in fv.SOC)
    for kind,x,y,z in fv.HARM:
        a,b,c=map(evalrow,(x,y,z))
        if kind in (1,3):assert a*b<=c*c
        else:
            k=a*b-c*(a+b)
            assert k<=0 or k*k<=4*c*c*a*b
    return words
def run_one():
    d=r.randint(1,4);u=r.randint(0,2);nn=r.randint(1,3);n=3+d+u+nn
    D=tuple(range(3,3+d));U=tuple(range(3+d,3+d+u));N=tuple(range(3+d+u,n))
    q=[0]*n
    def ad(i,j):q[j]|=1<<i
    om={i:set(r.sample(T,r.randrange(3))) for i in D}
    for i,j in product(D,T):
        if j not in om[i]:ad(i,j)
    for i,j in product(T,U):ad(i,j)
    for i,j in product(D,U):ad(i,j)
    for i,j in combinations(D,2):
        if om[i]<=om[j] and r.randrange(2):ad(i,j)
    for G in (U,N):
        for i,j in combinations(G,2):
            if r.randrange(2):ad(i,j)
    for G,H in ((D,N),(N,U)):
        for i,j in product(G,H):
            if r.randrange(2):ad(i,j)
    return run(q,om,D,U,N)
if __name__=='__main__':
    x=sum(run_one() for _ in range(80))
    print('80 arbitrary-neutral fixtures; exact marked words:',x)
