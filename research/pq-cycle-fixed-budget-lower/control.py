#!/usr/bin/env python3
"""Independent finite controls for hitting, exact-r gaps, and integrals."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

def can_avoid(family, blockers):
    return all(any(not (h & b) for h in family) for b in blockers)

def masks(n, k):
    return [sum(1<<i for i in cs) for j in range(min(n,k)+1)
            for cs in combinations(range(n),j)]

def hitting():
    checked=0
    for n in range(1,5):
        subs=range(1,1<<n)
        for r in range(2,6):
            blockers=masks(n,r-1)
            for q in range(1,min(r,len(subs))+1):
                for fam in combinations(subs,q):
                    expected=q==r and all(not (h&g) for h,g in combinations(fam,2))
                    assert can_avoid(fam,blockers)==expected,(n,r,fam)
                    checked+=1
    rng=Random(203)
    for _ in range(5000):
        n=rng.randint(2,8)
        r=rng.randint(2,5)
        q=rng.randint(1,min(r,(1<<n)-1))
        fam=rng.sample(range(1,1<<n),q)
        expected=q==r and all(not (h&g) for h,g in combinations(fam,2))
        assert can_avoid(fam,masks(n,r-1))==expected
        checked+=1
    return checked

def lengths(n, h):
    # Remove one gap then walk every bit in clockwise order.
    assert 0<h<(1<<n)-1
    start=next(i for i in range(n) if not (h>>i)&1)
    runs=[]
    c=0
    for j in range(1,n+1):
        if (h >> ((start+j)%n))&1:c+=1
        elif c:runs.append(c);c=0
    assert not c
    return runs

def gaps():
    controls=0
    for n in range(4,10):
        for ell in range(1,n-2):
            I=(1<<ell)-1
            available=list(range(ell+1,n-1))
            for r in range(2,min(4,len(available))+1):
                for c in product(range(r+1),repeat=len(available)):
                    if any(j not in c for j in range(1,r+1)):
                        continue
                    all_=[lengths(n, I|sum(1<<v for a,v in zip(c,available) if a==j))
                          for j in range(1,r+1)]
                    for i,j in combinations(range(r),2):
                        for a,b in ((i,j),(j,i)):
                            left=all_[a].copy()
                            left.remove(ell)
                            assert sum(k-1 for k in left)<=n-sum(k+1 for k in all_[b])
                            controls+=1
    return controls

def arithmetic():
    checks=0
    for r in range(2,65):
        y,z=F(1,r+1),F(1,r)
        assert F(1)-3*y>=0 and (2*r-1)*y-1>=0
        primitive=lambda x:x*x/2-r*x**3/3
        area=y**3/3+primitive(z)-primitive(y)
        assert area==F(1,6*r*r)-F(1,6*(r+1)**2)
        assert area>0
        if r==2: assert 1-F(1,2*r)+area==F(167,216)
        for j in range(1,65):
            x=z*F(j,65)
            s=min(x,1-r*x)
            assert 1-x-2*s>=0
            eta=F(1,40*r)
            k=40*r
            if s>eta:
                assert 1-x-(2+F(2,k))*(s-eta)>=eta
            checks+=1
    return checks

if __name__=='__main__':
    print('literal extra-set hitting cases',hitting())
    print('ordered gap comparisons within exact-r disjoint families',gaps())
    print('exact rational inequality controls',arithmetic())
    print('passed')
