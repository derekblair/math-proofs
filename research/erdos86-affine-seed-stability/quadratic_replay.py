#!/usr/bin/env python3
"""Literal bounded-parity square witnesses and GF(2) quadratic bias controls."""
from itertools import combinations
from random import Random
from replay import gf2rank

def coset(x,U):
    return min(x^u for u in U)

def build_witness(r,rng):
    a,b=rng.randrange(1<<r),rng.randrange(1<<r)
    U=set((0,a,b,a^b))
    q=(1<<r)//len(U)
    h=q*q+3
    dense=rng.sample(range(1<<r),(1<<(r-1))+1)
    g=set(dense)
    # External columns give each direction an independent invertible linear map.
    maps=[]
    for i in range(h):
        while True:
            rows=[rng.randrange(1<<r) for j in range(r)]
            if gf2rank(rows)==r:break
        maps.append(tuple(rows))
    def out(i,z):
        return sum((((s&z).bit_count()&1)<<j) for j,s in enumerate(maps[i]))
    def densecos(c):
        return 2*sum((c^u) in g for u in U)>len(U)
    pairs={}
    for z0 in range(1<<r):
        cs={}
        for i in range(1,h-1):
            c=coset(out(i,z0),U)
            if not densecos(c):continue
            for j in cs.setdefault(c,[]):
                pairs.setdefault((j,i),[]).append(z0)
            cs[c].append(i)
    assert pairs
    i,j=max(pairs,key=lambda k:len(pairs[k]))
    assert len(pairs[i,j])*(1<<(4*r+1))*h*(h-1)>=2
    z=pairs[i,j][0]
    def state(k,x):
        val=out(k,z)
        for p in range(h):
            if p!=k and x>>p&1:
                val^=a if k<p else b
        return val
    cols=(0,i,j,h-1)
    assert len(set(cols))==4
    for s in range(16):
        x=sum(((s>>k)&1)<<v for k,v in enumerate(cols))
        if all(w in g for w in (state(i,x),state(i,x^(1<<j)),state(j,x),state(j,x^(1<<i)))):
            return h
    raise AssertionError("missing literal square")

def calc_bias(n,pairs,linear):
    z=0
    for x in range(1<<n):
        parity=(x&linear).bit_count()
        for i,j in pairs:parity+=(x>>i&1)*(x>>j&1)
        z+=(-1 if parity&1 else 1)
    return z

if __name__=='__main__':
    rng=Random(183620)
    ct=0;mx=0
    for r in range(1,5):
        for _ in range(100):
            mx=max(mx,build_witness(r,rng));ct+=1
    print('literal four-edge Ramsey square witnesses:',ct,'largest constructed homogeneous group:',mx)
    ct=0
    for n in range(1,10):
        for _ in range(120):
            pairs=[(i,j) for i,j in combinations(range(n),2) if rng.randrange(2)]
            r=[0]*n
            for i,j in pairs:r[i]|=1<<j;r[j]|=1<<i
            d=gf2rank(r)
            z=calc_bias(n,pairs,rng.randrange(1<<n))
            assert not d&1 and z*z*(1<<d)<=1<<(2*n)
            ct+=1
    print('literal quadratic polar-rank/bias controls:',ct)
