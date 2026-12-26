"""Basis-normalized signed affine eight-point atlas, no moment filter."""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from pathlib import Path
import sys

def char(x,y):
    return 1-2*((x&y).bit_count()%2)

def walsh(S,n):
    return [sum(v*char(x,y) for x,v in S) for y in range(n)]

def canonrels(extra,r,neg):
    rel=[]
    for i,x in enumerate(extra):
        u=(1<<(r+1+i)) | (x<<1) | (1^(x.bit_count()%2))
        assert not (u.bit_count()%2)
        rel.append(u)
    span=[reduce(xor,(v for j,v in enumerate(rel) if i>>j&1),0)
          for i in range(1<<len(rel))]
    colors=[2*v.bit_count()+((v&neg).bit_count()%2) for v in span]
    # All linear actions in dimensions 0,1,2. For dimension two,
    # every permutation of its three nonzero vectors is linear.
    key=min((0,)+p for p in permutations(colors[1:]))
    return key

def do(r,out):
    n=1<<r
    basis=[0]+[1<<j for j in range(r)]
    spare=[x for x in range(n) if x not in basis]
    data={}
    for extra in combinations(spare,7-r):
        for bits in product((0,1),repeat=7-r):
            neg=sum(b<<(r+1+i) for i,b in enumerate(bits))
            key=canonrels(extra,r,neg)
            pts=list(zip(basis+list(extra), [1]*(r+1)+[1-2*b for b in bits]))
            # Ternary centered profiles must agree within each signed class,
            # up to sign gauges; compare absolute Walsh histograms and weight.
            f=[(v+13)%3-1 for v in walsh(pts,n)]
            a=[v*(128//n) for v in walsh(list(enumerate(f)),n)]
            profile=(sum(x!=0 for x in f)*(128//n),tuple(sorted(map(abs,a))))
            if key in data:
                prev,m,c=data[key]
                assert m==profile
                data[key]=(prev,m,c+1)
            else:
                data[key]=(pts,profile,1)
    for i,(key,(pts,(w,_),c)) in enumerate(sorted(data.items())):
        # Sign bit is encoded on physical point as a negative-sign flag.
        print(r,i,w,c,','.join(map(str,key)),*('%d:%d'%t for t in pts),file=out)
    return sum(c for _,_,c in data.values()),len(data)

with Path(sys.argv[1]).open('w') as dst:
    for r in (5,6,7):
        print(r,*do(r,dst))
