#!/usr/bin/env python3
from collections import Counter
from itertools import combinations,product
from random import Random
from replay import data,seed,fr,gf2rank

def test(n,rows,b,es,sq,per,rng):
    S=seed(es,rows,b)
    if any(set(z)<=S for z in sq):return False
    G=set(S);AA=Counter();A=[set() for x in range(1<<n)]
    pool=list(set(es)-S);rng.shuffle(pool)
    for x,i in pool:
        e=(x,i)
        if not any(all(f in G or f==e for f in z) for z in per[e]):
            G.add(e)
            if rows[i]:
                A[x].add(i);A[x^(1<<i)].add(i)
    assert not any(set(z)<=G for z in sq)
    outs=[jset for jset in ({j for j in range(n) if rows[i]>>j&1 and not rows[j]>>i&1} for i in range(n))]
    for i in range(n):
        Js=outs[i];best=()
        for r in range(len(Js),0,-1):
            good=[J for J in combinations(Js,r) if all(((rows[u]>>v)^(rows[v]>>u))&1 for u,v in combinations(J,2))]
            if good:best=good[0];break
        assert 2*gf2rank(rows[j]&sum(1<<k for k in best) for j in best)>=len(best)-1
        for x,isadded in enumerate(A):
            if i in isadded:
                assert all(not fr(rows,b,x,j) for j in best)
        AA[i]=len(best)
    for I in A:
        assert all(((rows[i]>>j)^(rows[j]>>i))&1 for i,j in combinations(I,2))
        if I:
            assert 2*max(AA[i] for i in I)>=len(I)-1
    for k in range(1,n+1):
        ct=sum(len(I)>=k for I in A)
        assert ct**4*(1<<max(0,k-3))<=(n*(1<<n))**4
    return True

if __name__=='__main__':
    rng=Random(86301);cases=0
    for n in range(2,9):
        edges,squares,per=data(n)
        pairs=list(combinations(range(n),2))
        patterns=product(range(4),repeat=len(pairs)) if n<=3 else (
            [rng.randrange(1,4) for _ in pairs] for _ in range(90))
        for pat in patterns:
            rows=[0]*n
            for (i,j),t in zip(pairs,pat):
                if t&1:rows[i]|=1<<j
                if t&2:rows[j]|=1<<i
            constants=range(1<<n) if n<=3 else [rng.randrange(1<<n)]
            for b in constants:
                cases+=test(n,rows,b,edges,squares,per,rng)
    print('literal generalized affine square-free seed controls:',cases)
