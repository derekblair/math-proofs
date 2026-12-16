#!/usr/bin/env python3
"""Literal coset-gap editing controls, not a replacement for the Ramsey proof."""
from random import Random
from fractions import Fraction as F
from replay import gf2rank

def form(n,r,rng):
    a=[]
    while len(a)<r:
        u=rng.randrange(1,1<<n)
        if gf2rank(a+[u])>len(a):a.append(u)
    return tuple(a),rng.randrange(1<<r)

def bits(forms,x):
    return sum(((a&x).bit_count()&1)<<j for j,a in enumerate(forms))

def test(n,k,m,rng):
    levels=list(range(1,n+2))
    fam=[]
    for _ in range(m):
        forms=[form(n,rng.randrange(n+1),rng) for _ in range(k)]
        truth=rng.getrandbits(1<<k)
        fam.append((forms,truth))
    counts=[]
    for a,b in zip(levels,levels[1:]):
        counts.append(sum(any(a<=len(fs)<b for fs,t in cosets) for cosets,g in fam))
    j=min(range(len(counts)),key=counts.__getitem__)
    a,b=levels[j:j+2]
    assert counts[j]*len(counts)<=k*m
    retained=0
    for cosets,g in fam:
        if any(a<=len(fs)<b for fs,t in cosets):continue
        retained+=1
        lows=[i for i,(fs,t) in enumerate(cosets) if len(fs)<a]
        high=[i for i in range(k) if i not in lows]
        assert all(len(cosets[i][0])>=b for i in high)
        bad=0
        for x in range(1<<n):
            ws=[bits(fs,x)==t for fs,t in cosets]
            u=sum(int(w)<<i for i,w in enumerate(ws))
            v=sum(int(ws[i])<<i for i in lows)
            bad+=((g>>u^g>>v)&1)
        assert F(bad,1<<n)<=sum(F(1,1<<len(cosets[i][0])) for i in high)
        assert F(bad,1<<n)<=F(k,1<<b)
        assert sum(len(cosets[i][0]) for i in lows)<=k*a
    assert retained==m-counts[j]

if __name__=='__main__':
    rng=Random(860073)
    n=0
    for k in (1,2,3,4):
        for _ in range(45):
            test(rng.randrange(2*k+1,2*k+4),k,rng.randrange(2,13),rng)
            n+=1
    print('literal coset-gap edit controls:',n)
