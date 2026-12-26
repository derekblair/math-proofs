#!/usr/bin/env python3
"""Independent finite checks for the ring gap inequality and coded cover."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def mask(items):
    return sum(1<<i for i in items)

def split(n,h):
    """Literal graph BFS rather than interval formulas."""
    unseen=h
    out=[]
    while unseen:
        wave=unseen & -unseen
        c=0
        while wave:
            v=wave & -wave
            wave ^= v
            if c&v:
                continue
            c |= v
            i=v.bit_length()-1
            wave |= h & ~c & ((1<<((i+1)%n))|(1<<((i-1)%n)))
        out.append(c)
        unseen &= ~c
    return out

def cyclic(n,start,ell):
    return mask((start+j)%n for j in range(ell))

def gaps():
    checked=0
    for n in range(3,11):
        for ell in range(1,n-2):
            I=cyclic(n,0,ell)
            extra=tuple(range(ell+1,n-1))
            for p in product(range(3),repeat=len(extra)):
                H=I|mask(i for i,a in zip(extra,p) if a==1)
                HH=I|mask(i for i,a in zip(extra,p) if a==2)
                if H==I or HH==I:
                    continue
                rs,rr=split(n,H),split(n,HH)
                assert I in rs and I in rr
                assert sum(v.bit_count()-1 for v in rs if v!=I)<=n-sum(v.bit_count()+1 for v in rr)
                assert sum(v.bit_count()-1 for v in rr if v!=I)<=n-sum(v.bit_count()+1 for v in rs)
                checked+=1
    return checked

def r(m):
    for a in range(2,m+1):
        if comb(a,a//2)>=m:
            return a
    raise AssertionError(m)

def construct(n):
    V=(1<<n)-1
    family={V}
    rmap={m:r(m) for m in range(5,65)}
    achieved=0
    for ell in range(1,n):
        options=[(n//m*(m-rmap[m]),m) for m in rmap if ell<n//m]
        intervals=[cyclic(n,i,ell) for i in range(n)]
        if not options:
            family.update(intervals)
            continue
        saved,m=max(options)
        q=n//m
        achieved+=saved
        words=list(combinations(range(rmap[m]),rmap[m]//2))[:m]
        assert len(words)==m
        for i in range(q):
            packed=[intervals[i+j*q] for j in range(m)]
            assert set(split(n,sum(packed)))==set(packed)
            for j in range(rmap[m]):
                H=sum(I for I,word in zip(packed,words) if j in word)
                if H:
                    family.add(H)
        family.update(intervals[q*m:])
    assert len(family)<=1+n*(n-1)-achieved
    return family

def valid(n,family):
    V=(1<<n)-1
    assert V in family
    witness={}
    for H in family:
        for I in split(n,H):
            witness.setdefault(I,[]).append(H)
    c=0
    for k in range(4):
        for s in combinations(range(n),k):
            R=mask(s)
            for I in split(n,V^R):
                assert any(not (H&R) for H in witness.get(I,())),(n,R,I)
                c+=1
    return c

def exact(n):
    """Minimum-cardinality literal covering all legal full live components."""
    V=(1<<n)-1
    obs=[(mask(s),I) for k in range(4) for s in combinations(range(n),k)
         for I in split(n,V^mask(s))]
    rows=[sum(1<<i for i,(R,I) in enumerate(obs) if not (h&R) and (h&I)==I)
          for h in range(1,V+1)]
    idx=[[w for w in rows if (w>>i)&1] for i in range(len(obs))]
    from functools import lru_cache
    @lru_cache(None)
    def solve(state):
        if not state:return 0
        j=min((i for i in range(len(obs)) if (state>>i)&1),key=lambda i:len(idx[i]))
        return 1+min(solve(state&~w) for w in idx[j])
    return solve((1<<len(obs))-1)

def coefficients():
    two=F(1,3)**3/3
    poly=lambda x:x*x/2-2*x**3/3
    extra=two+poly(F(1,2))-poly(F(1,3))
    assert extra==F(5,216) and extra+F(3,4)==F(167,216)
    upper4=1-(F(7,10)/20+F(1,2)*(F(1,10)-F(1,20))+F(1,3)*(F(1,6)-F(1,10))+F(1,5)*(F(1,5)-F(1,6)))
    assert upper4==F(41,45)
    b=S=F(0)
    for m in range(5,65):
        b=max(b,1-F(r(m),m))
        S+=b/F(m*(m+1))
    upper=1-S-b/65
    assert upper<F(901401,1000000)
    return upper

if __name__=='__main__':
    nlist=list(range(3,21))+[40,61,80]
    vals=[exact(n) for n in range(3,7)]
    print('gap-pair controls',gaps())
    print('exact t=3 optimum n=3..6',vals)
    print('archive-component coverage controls',sum(valid(n,construct(n)) for n in nlist))
    print('n=80 coded supports',len(construct(80)))
    print('upper exact rational',coefficients())
    print('passed')
