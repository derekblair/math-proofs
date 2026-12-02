#!/usr/bin/env python3
"""Independent finite sanity checks of arithmetic only, not a proof premise."""
from itertools import combinations_with_replacement, product
from collections import Counter

def ceil2(z):
    return -((-z)//2)

def positions():
    checks=0
    for a,b in product(range(1,17),repeat=2):
        p=2*a-1;q=a+b
        for i in range(1,a+1):
            for l in range(2*i-2,p):
                # lower bound minus I / O, using exact pools.
                assert ceil2(l)-(i-1)>=0
                assert ceil2(2*q-1-l)-(p-l)-b>=i-a
                checks+=2
        for j in range(1,b+1):
            for r in range(p+1,2*a+2*j-1):
                assert ceil2(2*q-1-r)-(b-j)>=0
                assert ceil2(r)-(r-p)-a>=-j
                checks+=2
        assert ceil2(p)-a>=0 and ceil2(2*q-1-p)-b>=0
    for q in range(1,65):
        for i in range(1,q+1):
            for p in range(1,2*i):
                assert ceil2(p)-p>=1-i
                assert ceil2(2*q-1-p)>=q-i
                checks+=2
    return checks

def queue(rows):
    P=0;used=0
    for v in rows:
        P=max(P,used+2*v);used+=v+1
    return P

def tests(x,y):
    a,b=len(y),len(x);q=a+b
    X,Y=sum(x),sum(y);P,Q=queue(y),queue(x)
    u,v=P-Y,Q-X;M=2*(X+Y+q);D=M-1
    assert a<=u<=Y and b<=v<=X
    assert u<=y[0]+a-1 and v<=x[0]+b-1
    assert D-(2*(X+Y+q+1-y[0]-1)-3)==2*y[0]+2
    assert D-(2*(X+Y+q+1-x[0]-1)-3)==2*x[0]+2
    if P<=2*y[0]+2 or Q<=2*x[0]+2:
        assert M-Q-Y-q>=X-x[0] and M-P-X-q>=Y-y[0]
        return 'one queue floor'
    h=2*Y+2*q-2*v+1;l=2*X+2*q-2*u+1
    assert P+Q-2<D
    if u<=X+a and v<=Y+b:
        assert h>=2*a+1 and l>=2*b+1
        assert D-(P-1)>=M//2 and D-(Q-1)>=M//2
        assert (X+v+a-2)+(Y+u+b-2)<M
        return 'moderate'
    if u<=X+a:return tests(y,x)
    k=next(j for j in range(1,a+1) if 2*y[j-1]+sum(v+1 for v in y[:j-1])==P)
    assert k>=2 and y[k-1]>=X+a-k+2
    assert Y>=k*(X+a-k+2)>=2*X+2*a
    assert h>=X+v+a-1 and M//2>Q-1 and M//2>=2*q
    assert D-(P-1)-X-q>=Y-y[0]
    if 2*y[0]+2>=X+q:
        assert h-1-(a-2)>Q-1
        assert (2*a-3)+(2*b-1)<M//2
        return 'extreme degree floor'
    assert 2*k>X+a-b+6>=a+6
    assert Y>=k*(X+2)>3*X+a-b-3
    assert h-M//2>2*a-2 and D-(P-1)>=Q
    return 'extreme intersection'
Q=[z[::-1] for k in range(1,5) for z in combinations_with_replacement(range(1,6),k)]
special=[((1,1,1),(5,)*10),((1,1,1,1),(6,)*12),
         ((3,3),(8,8)),((2,2),(11,9,8)),((5,4),(4,3))]
R=Counter(tests(x,y) for x,y in (*product(Q,Q),*special))
assert set(R)=={'one queue floor','moderate','extreme degree floor','extreme intersection'}
print('exact placement bound checks',positions())
print('sorted budget pairs in each branch',sorted(R.items()))
print('All checks use integers; no tournament or tree census.')
