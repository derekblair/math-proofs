#!/usr/bin/env python3
from itertools import combinations,product
from math import comb
from random import Random

Q=7
def subsets(items,k):return combinations(tuple(items),k)
def ev(c,x):
    z=0
    for a in c[::-1]:z=(z*x+a)%Q
    return z

def interpolate(points):
    k=len(points)
    A=[[pow(x,i,Q) for i in range(k)]+[y] for x,y in points]
    for i in range(k):
        j=next(j for j in range(i,k) if A[j][i])
        A[i],A[j]=A[j],A[i]
        u=pow(A[i][i],-1,Q)
        A[i]=[(z*u)%Q for z in A[i]]
        for j in range(k):
            if i!=j:
                v=A[j][i]
                A[j]=[(a-v*b)%Q for a,b in zip(A[j],A[i])]
    return tuple(row[-1] for row in A)

def distance(holders,t,available):
    return min(len(set().union(*(holders[i] for i in ids))&available)
               for ids in subsets(range(len(holders)),len(holders)-t+1))

def mismatch(c,live,obs):
    return sum(any(ev(c,x)!=v for x,v in obs[j].items()) for j in live)

def trial(kept,obs,t):
    vals={}
    for j in sorted(kept):
        for x,v in obs[j].items():
            vals.setdefault(x,v)
    assert len(vals)>=t
    return interpolate(list(sorted(vals.items()))[:t])

def check():
    rng=Random(754)
    attempts=successes=full=layouts=offaccepted=0
    for it in range(600):
        n=rng.randrange(4,9)
        m=rng.randrange(2,7)
        t=rng.randrange(1,min(m,4)+1)
        ds=set(range(n))
        H=[{j for j in ds if rng.random()<0.55} for _ in range(m)]
        if not all(H):continue
        E=set(rng.sample(sorted(ds),rng.randrange(2)))
        live=ds-E
        D=distance(H,t,ds)
        if D-len(E)<3:continue
        leak=distance(H,t,live)
        assert leak>=D-len(E)
        used=rng.choice((leak,D-len(E)))
        f=rng.randint(1,(used-1)//2)
        f0=rng.randint(1,f)
        F=set(rng.sample(sorted(live),f0))
        c=tuple(rng.randrange(Q) for _ in range(t))
        obs={j:{i+1:ev(c,i+1) for i,hi in enumerate(H) if j in hi} for j in live}
        for j in F:
            for x in obs[j]:
                obs[j][x]=rng.randrange(Q)
        assert mismatch(c,live,obs)<=f0
        r=used-1
        got=0
        for L in subsets(sorted(live),r):
            omitted=set(L)
            p=trial(live-omitted,obs,t)
            val=mismatch(p,live,obs)<=f
            if val:
                assert p==c
                successes+=1
                offaccepted+=not F<=omitted
            if F<=omitted:
                assert p==c and val
                got+=1
            attempts+=1
        assert got==comb(len(live)-f0,r-f0)
        assert got*comb(len(live),f0)==comb(len(live),r)*comb(r,f0)
        if layouts%7==0:
            choices=[b for b in product(range(Q),repeat=t) if mismatch(b,live,obs)<=f]
            assert choices==[c]
            full+=1
        layouts+=1
    print('overlap layouts',layouts,'literal trials',attempts,'validated',successes)
    print('accepted with a retained faulty domain',offaccepted,'exhaustive word checks',full)
if __name__=='__main__':check()
