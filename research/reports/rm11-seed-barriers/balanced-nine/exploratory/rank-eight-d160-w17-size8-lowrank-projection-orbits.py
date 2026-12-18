#!/usr/bin/env python3
"""Signed affine isometries of the centered quotient row."""
from itertools import permutations
import sys
r=int(sys.argv[1]);assert r in (4,5)
L=1<<r
N=7-r
flat=list(map(int,sys.argv[2:]));assert len(flat)==2*N
basis=(0,*(1<<j for j in range(r)))
v={**dict(zip(flat[:N],flat[N:])),**{x:1 for x in basis}}
def chi(x,y):return 1-2*((x&y).bit_count()%2)
a=[(((-1)**r*sum(s*chi(x,y) for y,s in v.items())+1)%3)-1 for x in range(L)]
G=[]
for B in permutations(v,r+1):
    t=B[0];lin=[x^t for x in B[1:]]
    inv={0:0}
    for i,w in enumerate(lin):
        if w in inv:break
        inv.update({u^w:x^(1<<i) for u,x in list(inv.items())})
    if len(inv)!=L:continue
    u=sum((v[B[i+1]]!=v[t])<<i for i in range(r))
    if {inv[y^t]:s*v[t]*chi(u,inv[y^t]) for y,s in v.items()}!=v:continue
    d=[sum((chi(x,b)<0)<<i for i,b in enumerate(lin))^u for x in range(L)]
    s=[v[t]*chi(x,t) for x in range(L)]
    assert all(a[x]==s[x]*a[d[x]] for x in range(L))
    G.append((d,s))
assert G
def action(x,g):
    d,s=g
    out=[0]*(3*L)
    for i in range(L):
        u,p,n=x[3*i:3*i+3]
        out[3*d[i]:3*d[i]+3]=[u,p,n] if s[i]>0 else [u,n,p]
    return tuple(out)
all_keys=set()
for l in sys.stdin:
    k=tuple(map(int,l.split()))
    assert len(k)==3*L and k not in all_keys
    all_keys.add(k)
left=all_keys.copy();count=0
while left:
    x=min(left)
    O={action(x,g) for g in G}
    assert O<=all_keys
    left-=O;count+=1
    print(*x)
print(f"{len(all_keys)} keys, {len(G)} maps, {count} orbits",file=sys.stderr)
