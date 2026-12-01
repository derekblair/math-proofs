#!/usr/bin/env python3
from itertools import product

def hits(d,m):
    return any(d+m <= t <= d+2*m for t in (8,16,32))

def oct_pair(i,j):
    return tuple(t for t in range(min(i,j)+1) if t<=2 and not hits(14,i+j-t))

assert oct_pair(1,1)==()
assert oct_pair(1,2)==(0,)
assert oct_pair(2,2)==(0,1)

stars=0
for leaves in product((1,2),repeat=3):
    for endpoints in product(*(oct_pair(2,j) for j in leaves)):
        stars+=1
        m=2+sum(leaves)-sum(endpoints)
        if hits(26,m): continue
        assert any(leaves[i]==leaves[j]==2 and endpoints[i]==endpoints[j]==0
                   and hits(20,6) for i,j in ((0,1),(0,2),(1,2)))
assert stars==27
print("All 27 O2-star mark-state assignments force a target")

fourpaths=0
for types in product((1,2),repeat=4):
    for rungs in product(*(oct_pair(i,j) for i,j in zip(types,types[1:]))):
        if hits(26,sum(types)-sum(rungs)): continue
        if any(hits(20,sum(types[i:i+3])-sum(rungs[i:i+2])) for i in (0,1)):continue
        assert types[0]==types[3]==2
        if types==(2,2,2,2):assert rungs==(0,1,0)
        fourpaths+=1
assert fourpaths==3
print("Exact four-window overlap and endpoint conditions passed")
