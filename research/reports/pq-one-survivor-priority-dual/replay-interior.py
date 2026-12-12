"""Exact checks for explicit rank and conic margins in the one-survivor lift."""
from fractions import Fraction as Q
from math import prod
import random

def audit(rows,rng):
    n=len(rows)
    cells=[(i,p) for i,row in enumerate(rows) for p in row if p]
    m=len(cells)
    pmin=min(p for _,p in cells)
    for mask in range(1,(1<<m)-1):
        selected=[Q(0) for _ in rows]
        for j,(i,p) in enumerate(cells):
            if mask>>j&1:
                selected[i]+=p
        rank=1-prod(1-r for r in selected)
        assert rank-sum(selected)/n>=pmin*pmin/n
    pairs=0
    y=pmin/(2*n)
    for row in rows:
        for i,p in enumerate(row):
            for q in row[i+1:]:
                if not (p and q):
                    continue
                a,b=p/n,q/n
                assert a>=2*y and b>=2*y
                assert (a-y)*(b-y)>=y*y
                pairs+=1
    for _ in range(10):
        a,b,y=(Q(rng.randrange(0,12),11) for j in range(3))
        if y*y>a*b:
            x,z=(-y,a) if a else (-(b+1),y)
            assert a*x*x+2*y*x*z+b*z*z<0
    return (1<<m)-2,pairs

if __name__=='__main__':
    rng=random.Random(905621)
    subsets=pairs=0
    for i in range(180):
        raw=[[rng.randrange(0,13) for _ in range(rng.randrange(1,4))]
             for _ in range(rng.randrange(2,5))]
        rows=[[Q(x,sum(r)) for x in r] if any(r) else [Q(j==0) for j in range(len(r))] for r in raw]
        a,b=audit(rows,rng)
        subsets+=a
        pairs+=b
    print(f'180 rational fixtures: {subsets} proper rank subsets, {pairs} baseline conic blocks')
