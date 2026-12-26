#!/usr/bin/env python3
"""Independent reference and exhaustive controls for independent-cut cube completion."""
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys

@cache
def cube(axis):
    pts=[0]
    for d in axis:
        pts += [x^d for x in pts]
    assert len(set(pts))==len(pts)
    return tuple(pts)

@cache
def local(known,r,limit,allowed):
    L=1<<r
    free=allowed&~known
    dist={}
    b=free
    axis_low=[sum(1<<i for i in range(L) if not ((i>>j)&1)) for j in range(r)]
    while True:
        v=b|known
        c=v.bit_count()
        if c<=limit:
            e=tuple(min(2,(v&(v>>(1<<j))&axis_low[j]).bit_count()) for j in range(r))
            if c<dist.get(e,limit+1):
                dist[e]=c
        if not b:
            break
        b=(b-1)&free
    return dist

def feasible(X,D,n,limit,A):
    if len(A)<limit or not X<=A:
        return False
    base=cube(D)
    mask={min(b^c for c in base):0 for b in range(n)}
    for x in X:
        v,r=min((x^c,i) for i,c in enumerate(base))
        mask[v]|=1<<r
    fold={(0,)*len(D):0}
    for rep,m in mask.items():
        allowed=sum(1<<i for i,x in enumerate(base) if (rep^x) in A)
        out={}
        for a,c in fold.items():
            for b,d in local(m,len(D),limit,allowed).items():
                if c+d>limit:
                    continue
                p=tuple(min(2,x+y) for x,y in zip(a,b))
                out[p]=min(out.get(p,limit+1),c+d)
        fold=out
    return fold.get((2,)*len(D),limit+1)<=limit

def brute(X,D,n,m,A):
    if not X<=A:
        return False
    for U in combinations(A-X,m-len(X)):
        S=X|set(U)
        if all(sum(x<(x^d) and (x^d) in S for x in S)>=2 for d in D):
            return True
    return False

if __name__=='__main__':
    rng=Random(822)
    for _ in range(1000):
        n=16
        D=tuple(rng.sample([1,2,4,8],rng.randrange(1,5)))
        X=set(rng.sample(range(n),rng.randrange(2,7)))
        m=rng.randrange(len(X),10)
        A=X|set(rng.sample(range(n),rng.randrange(n+1)))
        assert feasible(X,D,n,m,A)==brute(X,D,n,m,A), (X,D,m,A)
    print("1000 exhaustive conditional cube controls")
    D=(6,48,64,126)
    for a in sys.argv[1:]:
        bank=[set(map(int,s.split())) for s in Path(a).read_text().splitlines()]
        signs=[1]*8+([1,1,1,1] if Path(a).stem.startswith('k3') else [1,-1,-1,1])
        pts=[0,1,2,4,8,16,32,64,9,14,57,119]
        A={y for y in range(128) if sum(s*(-1)**((x&y).bit_count()%2) for x,s in zip(pts,signs))%3}
        print(Path(a).name, len(bank),len(A),sum(feasible(X,D,128,9,A) for X in bank))
