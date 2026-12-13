#!/usr/bin/env python3
"""Exact checks for the sharp two-star family."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from math import comb,factorial

def run(b):
    a=2*b+2; n=a+b+3; z=Counter()
    # Fix any order of each leaf set, then enumerate all words by components.
    for ids in combinations(range(n-1),b+1):
        ids=set(ids)
        X=iter([4]*b+[1]);Y=iter([5]*a+[2])
        w=tuple(next(X) if i in ids else next(Y) for i in range(n-1))
        for k in range(n):
            p=w[:k]+(0,)+w[k:]
            z['all']+=1
            for i,j in ((0,1),(0,2),(1,2)):
                z[i,j]+=p.index(i)<p.index(j)
            D=max(i for i,x in enumerate(p) if x>=4)
            z['pin']+=p.index(2)<D
            z['baseline']+=D<min(p.index(x) for x in range(3))
    den=z['all']
    assert den*factorial(a)*factorial(b)==factorial(n)//((a+1)*(b+1))
    assert z['baseline']*factorial(a)*factorial(b)==6*factorial(a+b)
    assert [F(z[i,j],den) for i,j in ((0,1),(0,2),(1,2))] == [
        F(b+1,b+2), F(a+1,a+2), F(a+1,a+b+2)]
    assert all(3*z[i,j]>2*den for i,j in ((0,1),(0,2),(1,2)))
    assert F(z['pin'],den)==F(b*(b+1),(a+b+1)*(a+b+2))
    return n,F(z['pin'],den),F(z['baseline'],den)
if __name__=='__main__':
    for b in (2,3,4,5):
        print(run(b))
