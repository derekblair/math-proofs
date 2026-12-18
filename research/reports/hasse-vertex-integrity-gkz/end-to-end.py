#!/usr/bin/env python3
"""Measure a complete explicit-poset to returned-count execution."""
from fractions import Fraction
from math import factorial
from importlib import import_module
r=import_module("replay")
g=import_module("moments")

def count_by_transport(p,C,depth_limit=3):
    n=len(p)
    pp=r.small_primes(n,n+1)
    m=1
    primes=[]
    for q in pp:
        m*=q
        primes.append(q)
        if m>factorial(n):break
    out=[]
    F=r.polynomials(p,(0,),C)
    N=sum(s*h for s,_,h in F)
    q=len(F)
    D=2
    columns=[];weights=[];lookup={}
    for t,(s,M,h) in enumerate(F):
        for a in r.tuples_sum(D,s):
            lookup[t,a]=len(columns)
            columns.append(tuple(int(i==t) for i in range(q))+a)
            weights.append(M.get(a,0))
    for j in range(D):
        lookup[-1,j]=len(columns)
        columns.append((0,)*q+tuple(int(i==j) for i in range(D)))
        weights.append(1)
    for prime in primes:
        alloc=r.allocation(D,[s for s,M,h in F],[h for s,M,h in F],[prime-1]*D)
        # A known feasible column realization, including zero-weight columns.
        path=[lookup[k] for k,m in sorted(alloc.items()) for _ in range(m)]
        for depth in range(1,depth_limit+1):
            try:
                value=g.Transport(columns,depth).at(path,weights)
                break
            except g.Unforced:
                continue
        else:
            raise g.Unforced("the replay uses a bounded direct attempt")
        term=value*(-1)**(N+D)
        for s,M,h in F:
            term*=Fraction(factorial(h),factorial(s)**h)
        z=term.numerator*pow(term.denominator,-1,prime)%prime
        assert z==r.direct_gkz(D,F,prime)
        out.append((z,prime))
    X,M=r.crt(out)
    assert M>factorial(n)
    return X,len(primes)

if __name__=="__main__":
    cases=0;res=0
    for p,C in [
        ([0,0,2],[(1,2)]),
        ([2,0,2],[(1,2)]),
        ([2|8,0,2,0,8],[(1,2),(3,4)]),
        ([0,0,1|2,0,1|8],[(1,2),(3,4)]),
        ([0,0,2,0,8],[(1,2),(3,4)]),
    ]:
        p=r.closure(p)
        c,np=count_by_transport(p,C)
        assert c==r.ideal_count(p)
        print(len(p),c,np,flush=True)
        cases+=1;res+=np
    print(cases,"complete posets,",res,"prime reconstructions")
