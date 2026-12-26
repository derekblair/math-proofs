#!/usr/bin/env python3
"""Reduce the rank-four six-site row by all affine spectral symmetries."""
import itertools
import sys

extra = int(sys.argv[1])
assert extra in (3,7)
chi = lambda x,y: 1-2*((x&y).bit_count()%2)
points = (0,1,2,4,8,extra)
a = tuple((5-2*x.bit_count()+chi(x,extra)+130)%3-1 for x in range(16))
support = [x for x in range(16) if a[x]]
maps = []
for b in itertools.permutations(points):
    t = b[0]
    lin = [x^t for x in b[1:5]]
    if (t ^ lin[0] ^ lin[1] ^ (lin[2] if extra==7 else 0)) != b[5]:
        continue
    dual = [sum((chi(x,v)<0)<<j for j,v in enumerate(lin)) for x in range(16)]
    signs = [chi(t,x) for x in range(16)]
    assert len(set(dual)) == 16
    assert all(a[x] == signs[x]*a[dual[x]] for x in range(16))
    maps.append((dual,signs))
assert len(maps)==48
pool = []
for row in sys.stdin:
    p,y,sign,*values = map(int,row.split())
    assert len(values)==9 and p in (0,1) and (not p or a[y]==0)
    xr = y if p else 0
    for x,v in zip(support,values):
        if v&1: xr ^= x
    if not xr:
        pool.append((p,y,sign,tuple(values)))
orig = set(pool)
assert len(orig)==len(pool)
left = orig.copy()
while left:
    p,y,sign,values = item = min(left)
    full = dict(zip(support,values))
    for dual,sg in maps:
        vv = {dual[x]:v for x,v in full.items()}
        mate=(p,dual[y] if p else 0,sign*sg[y] if p else -1,tuple(vv[x] for x in support))
        assert mate in orig
        left.discard(mate)
    print(p,y,sign,*values)
print(f"input={len(pool)} group={len(maps)}",file=sys.stderr)
