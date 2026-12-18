#!/usr/bin/env python3
from itertools import product

I=(0,1,2,3); T=(0,1,3,2); L=(0,2,1,3); R=(0,3,1,2)
palettes=[I,L,R,T,(0,2,3,1),(0,3,2,1)]
def mapword(p,x):
    return sum(p[(x>>(2*i))&3]<<(2*i) for i in range(6))
def comp(p,q):
    return tuple(p[i] for i in q)
def at(i,c=1):
    return c<<(2*i)
def total(w):
    x=0
    for r in range(6):x^=(w>>(2*r))&3
    return x
def centered5(u):
    return u|(total(u)<<(2*5))
W={centered5(u)for u in range(1024)}
def step(F,q):
    return {mapword(L,f)^mapword(R,q)for f in F}|{mapword(R,f)^mapword(L,q)for f in F}
def affineStep(G,q):
    return {(comp(L,p),mapword(L,f)^mapword(R,q))for p,f in G}|{(comp(R,p),mapword(R,f)^mapword(L,q))for p,f in G}
def mono(x,r):
    return at(x)^at(r)
for x,y in product(range(6),repeat=2):
    u,v=mono(x,0),mono(y,0)
    c=mapword(L,mapword(R,u))^mapword(R,v)
    d=at(x)^at(y)
    for f in W:
        Z=step(step({f,mapword(T,f)},u),v)
        assert f^c in Z and f^c^d in Z
print('literal three-color palette oracle: 36×1024 centered mono pair tests')

for g in range(8):
    Z={(I,0)}
    for i in range(g):Z=affineStep(Z,0)
    assert {p[1]for p,_ in Z}==({1}if g==0 else {2,3}if g==1 else {1,2,3})
print('literal gap directions: 0 keeps, 1 switches, ≥2 arbitrary')

seq=[i for j in range(1,6)for i in (0,j)]
F={0}
for x in seq+[0]+seq:F=step(F,mono(x,0))
assert F==W
print('direct 21-fork 6-marker mono example: all 1024 loads from one input load')
S={1,3,5}; t=[1,3,1,5]
G={(I,0),(T,0)}
for x in [1,1]+t+[1]+t:G=affineStep(G,mono(x,1))
allowed={(p,sum(c<<(2*i)for i,c in zip(sorted(S),colors)))for p in palettes for colors in product(range(4),repeat=len(S))
       if colors[0]^colors[1]^colors[2]==0}
assert G==allowed and len(G)==96
print('direct confined S={1,3,5} example: all 96 affine maps, including pure periods')
W0=[1,3,5,1,4];S0=sorted(set(W0))
G={(I,0),(T,0)}
for x in W0*(2*len(S0)):G=affineStep(G,mono(x,S0[0]))
allowed={(p,sum(c<<(2*i)for i,c in zip(S0,cs)))for p in palettes for cs in product(range(4),repeat=len(S0))
    if not (cs[0]^cs[1]^cs[2]^cs[3])}
assert G==allowed
print('eight repeated four-label words: all 384 confined affine maps')
