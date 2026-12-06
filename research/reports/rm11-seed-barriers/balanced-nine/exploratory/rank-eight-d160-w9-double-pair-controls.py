#!/usr/bin/env python3
"""Exact brute-force differentials for the double-pair cut."""
from collections import Counter
from itertools import combinations
from random import Random
R=Random(1609)

def pairs(s,d):
    return sum(x^y==d for x,y in combinations(s,2))

def xorperm(s,d,n):
    for j in range(n.bit_length()-1):
        if not d>>j&1:continue
        m=sum(1<<x for x in range(n) if not x>>j&1)
        s=((s&m)<<(1<<j))|((s&~m)>>(1<<j))
    return s

for _ in range(800):
    w=R.choice((16,32))
    X=set(R.sample(range(w),R.randrange(8)))
    Y=set(R.sample(list(set(range(w))-X),R.randrange(9)))
    d=R.randrange(1,w)
    n=R.randrange(len(Y)+1)
    x=sum(1<<t for t in X)
    y=sum(1<<t for t in Y)
    A=xorperm(x,d,w)
    B=xorperm(y,d,w)
    assert A==sum(1<<(u^d) for u in X) and B==sum(1<<(u^d) for u in Y)
    add=min(n,(x&B).bit_count())
    b=(A&x).bit_count()//2+add+min((n-add)//2,(B&y).bit_count()//2)
    assert b==max(pairs(X|set(V),d) for V in combinations(Y,n))

for _ in range(500):
    w=16
    k=R.choice((7,8,9));X=set(R.sample(range(w),k))
    Y=set(R.sample(list(set(range(w))-X),R.randrange(3,7)))
    D=set(R.sample(range(1,w),R.randrange(7)))
    def test(V):return all(pairs(X|set(V),d)>=2 for d in D)
    exact=any(test(u) for u in combinations(Y,9-k))
    if k==9:
        quick=all(pairs(X,d)>=2 for d in D)
    elif k==8:
        D1={d for d in D if pairs(X,d)==1}
        z=set(Y)
        for d in D1:z&={x^d for x in X}
        quick=bool(z) and all(pairs(X,d)>=1 for d in D)
    else:
        D0={d for d in D if pairs(X,d)==0}
        D1={d for d in D if pairs(X,d)==1}
        z=set(Y)
        for d in D0:z&={x^d for x in X}
        quick=any(all((u^d in X) or (v^d in X) or ((u^v)==d) for d in D1)
            for u,v in combinations(z,2))
    assert exact==quick
print('800 exhaustive local matching capacity controls; 500 exact zero/one/two-unknown completion controls')

for r in range(4,8):
    P=[0,*[1<<j for j in range(r)]];T=set(range(1<<r))-set(P)
    counts=Counter()
    for U in combinations(sorted(T),9-len(P)):
        freq=Counter(x^y for x,y in combinations([*P,*U],2))
        counts[sum(p>=2 for p in freq.values())]+=1
    print('projected support rank',r,'number normalized',sum(counts.values()),'maximum two-pair directions',max(counts))
