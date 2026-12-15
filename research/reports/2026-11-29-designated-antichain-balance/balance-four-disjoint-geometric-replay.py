#!/usr/bin/env python3
"""Check real labelled posets independently of the finite Farkas replay."""
from itertools import permutations, combinations, product
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
seed=Random(614029)

T=tuple(range(4)); W=tuple(permutations(T)); PAIRS=tuple(combinations(T,2))
def fixture(dmatch,umatch,nN,repeat):
    groups=lambda e:(*e,*((i,) for i in T if i not in sum(e,())))
    GS=(groups(dmatch),groups(umatch))
    # keep all named cohorts admissible; optional repetitions and empty types.
    samples=(list(range(len(GS[0]))),list(range(len(GS[1]))))
    for side in (0,1):
        for _ in range(repeat):
            samples[side].append(seed.randrange(-1,len(GS[side])))
    D=list(range(4,4+len(samples[0])))
    U=list(range(4+len(D),4+len(D)+len(samples[1])))
    N=list(range(4+len(D)+len(U), 4+len(D)+len(U)+nN))
    allx=D+U+N;n=len(allx)+4
    obs={x:frozenset(GS[s][g]) if g>=0 else frozenset()
         for s,L in enumerate((D,U)) for x,g in zip(L,samples[s])}
    cohort={x:g for L,G in zip((D,U),samples) for x,g in zip(L,G)}
    pre=[0]*n
    def ad(a,b):pre[b]|=1<<a
    for d,u in product(D,U):
        if len(obs[d]|obs[u])<4 or seed.randrange(2)==0:
            ad(d,u)
    for a,b in combinations(D,2):
        if obs[a]<=obs[b] and seed.randrange(2):ad(a,b)
    for a,b in combinations(U,2):
        if obs[a]>=obs[b] and seed.randrange(2):ad(a,b)
    for a,b in combinations(N,2):
        if seed.randrange(2):ad(a,b)
    for a,b in product(D,N):
        if seed.randrange(2):ad(a,b)
    for a,b in product(N,U):
        if seed.randrange(2):ad(a,b)
    return n,D,U,N,GS,obs,cohort,pre

def run(F):
    n,D,U,N,GS,obs,cohort,pre=F;full=(1<<n)-1;stats=Counter()
    def count(p):
        @lru_cache(None)
        def q(s):
            if s==full:return 1
            return sum(q(s|1<<x) for x in range(n) if not(s>>x&1) and not(p[x]&~s))
        return q(0)
    def exact(p,w):
        for a,b in zip(w,w[1:]):p[b]|=1<<a
        return count(p)
    pre_literal=pre.copy()
    for d in D:
        for t in set(T)-obs[d]:pre_literal[t]|=1<<d
    for u in U:
        for t in set(T)-obs[u]:pre_literal[u]|=1<<t
    def literal(w):return exact(pre_literal.copy(),w)
    gets=lambda x:tuple((i,r) for i,g in enumerate(x) for r in range(1,len(g)+1))
    modes=tuple(((-1,0),*gets(G)) for G in GS)
    @lru_cache(None)
    def can(I,r,J,h):
        p=pre.copy()
        for d in D:p[r if cohort[d] in I else 0]|=1<<d
        for u in U:p[u]|=1<<(3-h if cohort[u] in J else 3)
        return exact(p,T)
    def atom(a,b):
        i,r=a;j,h=b
        I=(i,) if i>=0 else ();J=(j,) if j>=0 else ()
        z=can(I,r,J,h)
        if r:z-=can(I,r-1,J,h)
        if h:z-=can(I,r,J,h-1)
        if r and h:z+=can(I,r-1,J,h-1)
        assert z>=0
        return z
    atoms={(a,b):atom(a,b) for a,b in product(*modes)}
    c=can((),0,(),0);assert c>0
    z=count(pre_literal); zz=0; ss=Counter()
    for w in W:
        def ok(side,m):
            i,r=m
            return not r or set((w if side==0 else w[::-1])[:r])<=set(GS[side][i])
        v=sum(weight for ab,weight in atoms.items() if all(ok(s,ab[s]) for s in (0,1)))
        true=literal(w)
        assert v==true,(F,w,v,true)
        zz+=v
        for p in PAIRS:
            if w.index(p[0])<w.index(p[1]):ss[p]+=true
        stats['literal T words']+=1
    assert z==zz and c*24*comb(n,4)*comb(len(D)+len(U),len(D))>=z
    assert any(3*min(v,z-v)>=z+4*c for v in ss.values())
    closure=pre_literal.copy()
    for mid in range(n):
        for j in range(n):
            if closure[j]>>mid&1:closure[j]|=closure[mid]
    for x in D+U:
        assert set(obs[x])=={t for t in T if not (closure[t]>>x&1 or closure[x]>>t&1)}
    for i,j in product(D,U):
        if not (closure[j]>>i&1) and len(obs[i]|obs[j])==4:
            stats['incomparable complementary-DU pairs']+=1
    for side in (0,1):
        def synth(G,r,H,h):return can(G,r,H,h) if side==0 else can(H,h,G,r)
        g=tuple(range(len(GS[side])))
        for k,h in modes[1-side]:
            H=(k,) if k>=0 else ()
            C=synth((),0,H,h)
            assert C==sum(weight for ab,weight in atoms.items()
                if ab[side][1]==0 and (ab[1-side][1]==0 or ab[1-side][0]==k and ab[1-side][1]<=h))
            for r in range(1,len(g)):
                for I in combinations(g,r):
                    J=tuple(i for i in g if i not in I)
                    A,B=synth(I,1,H,h),synth(J,1,H,h)
                    assert (A-C)*(B-C)<=C*C
                    stats['rank-one products']+=1
                    if h<=1:
                        A,B=synth(I,2,H,h),synth(J,2,H,h)
                        u=A*B-C*(A+B)
                        assert u<=0 or 4*C*C*A*B>=u*u
                        stats['rank-two harmonic']+=1
    return stats
if __name__=='__main__':
    shapes=[((),((0,1),)),(((2,3),),((0,1),)),(((0,3),),((0,2),)),(((0,1),(2,3)),((0,2),(1,3)))]
    out=Counter()
    for i in range(80):
        a,b=shapes[i%len(shapes)]
        F=fixture(a,b,1+i%2,i%3)
        out+=run(F)
    print('80 actual neutral fixtures',out)
