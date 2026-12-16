#!/usr/bin/env python3
"""Independent literal palette/merge recheck on fixed positive and negative target rows."""
from pathlib import Path
from itertools import permutations,product,combinations
from random import Random
from functools import reduce
from operator import xor
import sys

PAL=[(0,)+p for p in permutations((1,2,3))]
TOTAL={w+(reduce(xor,w),) for w in product(range(4),repeat=5)}

def decode(z, stem):
    p,v=divmod(z,16)
    c=tuple((2*(p>>j&1)+(v>>j&1)) for j in range(4))
    c=c+(1^reduce(xor,c),)
    if stem==1:return c
    return tuple((0,2,1,3)[x] for x in c)
def rows(path):
    return [tuple(int(x,16) for x in l.split()) for l in Path(path).read_text().splitlines()]
def legal_has_H(mode,M):
    return any(all(16*p+v in M for p in range(16)) for v in range(16))
def good(row):
    mode,H,V,*a=row
    mask=sum(a[i]<<(64*i) for i in range(4))
    opposite=[decode(z,2) for z in range(256) if mask>>z&1]
    xopts=((1,2),(0,1,2),(1,2,3))[mode]
    allowed=set()
    for z in range(256):
        c=decode(z,1)
        if not any(c[4]==x and b[4]==(3^x) and c[:4]==b[:4]
                   for b in opposite for x in xopts):
            allowed.add(z)
    allowed={z for z in allowed if (z&240)+((z&15)^(z>>4)) in allowed}
    assert legal_has_H(mode,allowed)
    D=set()
    for z in allowed:
        c=decode(z,1)
        for b in opposite:
            other=tuple(a^x for a,x in zip(c[:4],b[:4]))
            for x in xopts:
                D.add(other+(c[4]^x,b[4]^x^3))
    assert D<=TOTAL
    D={tuple(p[x] for x in w) for p in PAL for w in D}
    for i,j in combinations(range(6),2):
        # Faster invariant quotient coordinate: combined i+j at i, then omit j.
        out={w[:i]+(w[i]^w[j],)+w[i+1:j]+w[j+1:] for w in D}
        if len(out)<256:
            return False
    return True
def check(s,t):
    source=rows(s); terminal=set(rows(t));R=Random(255)
    sampled=set(R.sample(source,16)) | set(R.sample(list(sorted(set(source)-terminal)),8))
    for row in sampled: assert good(row)==(row in terminal),row
    print('PASS independent physical palettes and 15 pair projections on',len(sampled),'targets')
if __name__=='__main__':
    check(sys.argv[1],sys.argv[2])
