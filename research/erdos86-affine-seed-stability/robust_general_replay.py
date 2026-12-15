#!/usr/bin/env python3
from collections import Counter
from itertools import combinations, product
from random import Random
from replay import data,seed,fr

def test(n,rows,b,es,sq,per,rng):
    S=seed(es,rows,b);m=1<<(n-1);N=2*m
    if any(set(z)<=S for z in sq):return False
    D=[[j for j in range(n) if rows[j] and (rows[i]>>j)&1 and not (rows[j]>>i)&1]
       for i in range(n)]
    k0=sum(not r and not (b>>i)&1 for i,r in enumerate(rows))
    assert 2*len(S)<=(n-k0+1)*m
    R={e for e in S if rng.randrange(9)==0}
    G=S-R;A=set()
    pool=list(set(es)-S);rng.shuffle(pool)
    for x,i in pool:
        e=(x,i)
        if not any(all(f in G or f==e for f in z) for z in per[e]):
            G.add(e);A.add(e)
    assert not any(set(z)<=G for z in sq)
    for i,Js in enumerate(D):
        if not rows[i]:continue
        ws=[sum(fr(rows,b,x,j) for j in Js) for x in range(N) if not x>>i&1]
        assert sum(2*w for w in ws)==m*len(Js)
        assert sum((2*w-len(Js))**2 for w in ws)<=m*len(Js)
        if Js:assert sum(4*w<=len(Js) for w in ws)*len(Js)<=4*m
    for K in range(1,n+2):
        low={(x,i) for x,i in A if rows[i] and len(D[i])<K}
        high={(x,i) for x,i in A if rows[i] and len(D[i])>=K}
        e=sum(4*sum(fr(rows,b,x,j) for j in D[i])<=len(D[i]) for x,i in high)
        h=sum(4*sum(fr(rows,b,x,j) for j in D[i])>len(D[i]) for x,i in high)
        assert e*K<=4*n*m and h*K<=4*len(R)*(n-1)
        vc=Counter(v for x,i in low for v in [x,x^(1<<i)])
        assert sum(l*(l-1)//2-K*l for l in vc.values())<=len(R)*(n-1)
        assert 2*len(low)**2-(2*K+1)*N*len(low)<=len(R)*(n-1)*N
    return True

if __name__=='__main__':
    rng=Random(86531);ct=0
    for n in range(2,10):
        es,sq,per=data(n);pairs=list(combinations(range(n),2))
        patterns=product(range(4),repeat=len(pairs)) if n<=3 else (
          [rng.randrange(1,4) for _ in pairs] for _ in range(100))
        for pat in patterns:
            rows=[0]*n
            for (i,j),v in zip(pairs,pat):
                if v&1:rows[i]|=1<<j
                if v&2:rows[j]|=1<<i
            for b in (range(1<<n) if n<=3 else [rng.randrange(1<<n)]):
                ct+=test(n,rows,b,es,sq,per,rng)
    print('arbitrary affine seed literal edit/variance controls:',ct)
