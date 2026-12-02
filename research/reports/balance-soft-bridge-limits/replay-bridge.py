#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product

def clip(P):
    Q=[]
    for a,b in zip(P,P[1:]+P[:1]):
        p,q=a[0]-a[1],b[0]-b[1]
        if p<=0:Q.append(a)
        if p*q<0:
            t=p/(p-q)
            Q.append(tuple(x+t*(y-x) for x,y in zip(a,b)))
    return Q

def area(P):
    return abs(sum(a*d-b*c for (a,b),(c,d) in zip(P,P[1:]+P[:1])))/2
n=0
for x,y in product([F(k,17) for k in range(18)],repeat=2):
    p=[(0,y),(x,y),(x,F(1)),(0,F(1))]
    A=area(clip(p));R=x*(1-y)
    assert A==R-max(x-y,F(0))**2/2
    assert R/2<=A<=R
    n+=1
print(n,'independent exact bridge volume and loss checks')
