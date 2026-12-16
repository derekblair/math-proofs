#!/usr/bin/env python3
"""Recompute colour row blocking directly on every candidate literal triple."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

L=(0,2,1,3);R=(0,3,1,2);tau=(0,1,3,2)

@lru_cache(None)
def render(m,p,q):
    labels=[j for j in range(6) if j!=m]
    full=[0]*6
    s=1
    for k,j in enumerate(labels[:-1]):
        u=2*(q>>(k+4)&1)+(q>>k&1)
        full[j]=u;s^=u
    full[labels[-1]]=s
    return sum(p[v]<<(2*j) for j,v in enumerate(full[:5]))

@lru_cache(None)
def coords(f):
    out=[]
    while f:
        j=f&-f
        out.append(j.bit_length()-1)
        f^=j
    return out

@lru_cache(None)
def known_geometry(i,j,f,g):
    cc={render(i,L,x)^render(j,R,y) for x,y in product(coords(f),coords(g))}
    return cc|{sum(tau[q>>(2*k)&3]<<(2*k)for k in range(5))for q in cc}

@lru_cache(None)
def row_check(i,j,a,b,u):
    opp=known_geometry(i,j,a,b)
    twig=[render(1,R,v) for v in coords(u)]
    for v in range(16):
        # If one point of this horizontal row or its tau image
        # meets the actual opponent, no true horizontal row at v
        # can lie in an inverse disjointness mask.
        ok=False
        for p in range(16):
            q=16*p+v
            left=render(0,L,q)
            right=render(0,L,q^p)
            if any(left^x in opp or right^x in opp for x in twig):
                ok=True
                break
        if not ok:return False
    return True

def main():
    count=0
    for ll in Path(sys.argv[1]).read_text().splitlines():
        nums=[int(q,16)for q in ll.split()]
        i,j=nums[:2]
        masks=[sum(nums[2+4*k+t]<<(64*t) for t in range(4)) for k in range(3)]
        assert row_check(i,j,*masks)
        count+=1
    assert count==11664
    print("PASS independent literal physical 6-coordinate inverse, every H row blocked in",count,"triples")

if __name__=='__main__':main()
