"""Exact fraction checks for the LP envelope and overlapping-row support oracle."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

def grid(d):
    T=[d]
    while T[-1]<1/d:
        T.append(min(1/d,T[-1]*(1+d)))
    return T,[x*x for x in T]

def tangent(a,b,T,T2):
    if not a:
        return b/(2*T[-1])
    k=bisect_right(T2,b/a)
    return min((t*a+b/t)/2 for t in T[max(0,k-1):k+1])

def checks():
    rng=Random(1791934)
    pairs=0
    for d in map(Q,('1/8','1/13','1/50','1/100')):
        T,T2=grid(d)
        assert T[0]==d and T[-1]==1/d
        assert all(1<T[i+1]/T[i]<=1+d for i in range(len(T)-1))
        cases=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1)),(Q(1),Q(1))]
        for _ in range(1000):
            a,b=(Q(rng.randrange(1001),1000) for _ in range(2))
            cases.append((a,b))
        for a,b in cases:
            y=tangent(a,b,T,T2)
            assert y>=0 and y*y>=a*b
            assert y<=d or (y-d)**2<=a*b
            pairs+=1
    trials=atoms=0
    for _ in range(420):
        axes=[list(range(rng.randrange(2,4))) for _ in range(3)]
        # Two distinct, overlapping two-coordinate profiles plus one singleton half the time.
        rows=[(0,1),(1,2)] + ([(2,)] if trials%2 else [])
        cells=[(i,t) for i,row in enumerate(rows) for t in product(*(axes[j] for j in row))]
        masses=[[rng.randint(0,6) for _ in ax] for ax in axes]
        masses=[m if sum(m) else [1]+m[1:] for m in masses]
        prob=[[Q(t,sum(m)) for t in m] for m in masses]
        p={c:rng.randrange(-9,10) for c in cells}
        rank={c:i for i,c in enumerate(sorted(cells,key=lambda c:(p[c],c)))}
        law=Counter()
        support=Q(0)
        for z in product(*axes):
            zprob=prod(prob[i][z[i]] for i in range(len(axes)))
            offers=[(i,tuple(z[j] for j in row)) for i,row in enumerate(rows)]
            win=max(offers,key=rank.__getitem__)
            law[win]+=zprob
            support+=zprob*max(p[c] for c in offers)
            atoms+=1
        assert sum(law.values())==1
        assert support==sum(p[c]*q for c,q in law.items())
        trials+=1
    return pairs,trials,atoms

if __name__=='__main__':
    p,r,a=checks()
    print(f'{p} exact tangent pairs; {r} overlapping-profile policies across {a} literal atoms')
