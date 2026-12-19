#!/usr/bin/env python3
"""Exact interval-star extraction: labelled ideal counts vs rational moments."""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import factorial, prod, isqrt
from random import Random


def prime_above(x):
    return next(p for p in range(x+1,2*x+2)
                if p>1 and all(p%d for d in range(2,isqrt(p)+1)))


def padding(k, arcs, target, p):
    beta = [sum(d for _,j,d in arcs if j<=t) for t in range(1,k+1)]
    ds = [p-target-1-beta[0]]
    ds += [p-1-(b-a) for a,b in zip(beta,beta[1:])]
    assert all(x>=0 for x in ds)
    return tuple(ds)


def to_residue(x,p):
    assert x.denominator%p
    return (x.numerator*pow(x.denominator,-1,p))%p


def exact_expansion(k, arcs, pad, target):
    vol, coef = Fraction(0),0
    for choices in product((0,1),repeat=len(arcs)):
        powers = list(pad)+[0]
        loads = [0]*k
        for (i,j,d), b in zip(arcs, choices):
            powers[(i if b else j)-1]+=d
            if b:
                for t in range(i,j):
                    loads[t-1]+=d
        acc = 0
        den = 1
        for t,e in enumerate(powers[:-1],1):
            acc+=e
            den*=acc+t
        sign = (-1)**sum(choices)
        vol+= Fraction(sign,den)
        if all(l==target for l in loads):
            coef+=sign
    return vol/prod(d for _,_,d in arcs),coef


def grouped_count(k, arcs, pads):
    leafs = tuple(d-1 for _,_,d in arcs)
    masks = [sum(1<<a for a,(_,j,_) in enumerate(arcs) if j==t)
             for t in range(k+1)]
    full=(1<<len(arcs))-1

    @lru_cache(None)
    def visit(core,mask,lf,du):
        if core==k and mask==full:
            assert not any(lf) and not any(du)
            return 1
        out=0
        for a,v in enumerate(lf):
            if v:
                out+=v*visit(core,mask,lf[:a]+(v-1,)+lf[a+1:],du)
        for a,v in enumerate(du):
            if v:
                out+=v*visit(core,mask,lf,du[:a]+(v-1,)+du[a+1:])
        for a,(i,j,_) in enumerate(arcs):
            if i<=core<j and not lf[a] and not mask>>a&1:
                out+=visit(core,mask|1<<a,lf,du)
        if core<k and du[core]==0 and mask&masks[core+1]==masks[core+1]:
            out+=visit(core+1,mask,lf,du)
        return out
    return visit(0,0,leafs,pads)


def literal_count(k, arcs, pad):
    rows=[0]+[1<<(i-1) for i in range(1,k)]
    for i,j,d in arcs:
        root=len(rows)
        rows.append(1<<(i-1))
        if j<=k:
            rows[j-1]|=1<<root
        for _ in range(d-1):
            rows[root]|=1<<len(rows)
            rows.append(0)
    for j,c in enumerate(pad):
        for _ in range(c):
            rows[j]|=1<<len(rows)
            rows.append(0)
    @lru_cache(None)
    def visit(mask):
        if mask==(1<<len(rows))-1:
            return 1
        return sum(visit(mask|(1<<v)) for v,need in enumerate(rows)
                   if not mask>>v&1 and not need&~mask)
    return visit(0)


def run():
    rng=Random(82639)
    count_tests=literal_tests=positive=negative=0
    for k in range(1,5):
        for i in range(30):
            # In half the fixtures a full chain of unit arcs can hit the target.
            arcs=[(u,u+1,1) for u in range(1,k+1)] if i%2==0 else []
            for _ in range(i%3):
                v=rng.randint(1,k)
                arcs.append((v,rng.randint(v+1,k+1),rng.randint(1,3)))
            target=1 if i%2==0 else rng.randrange(0,1+sum(d for _,_,d in arcs))
            p=prime_above(max(k,target+1+sum(d for _,_,d in arcs)))
            pad=padding(k,arcs,target,p)
            n=k+sum(pad)+sum(d for _,_,d in arcs)
            g=grouped_count(k,arcs,pad)
            expected,signed=exact_expansion(k,arcs,pad,target)
            assert Fraction(g,factorial(n))==expected
            if n<=16:
                assert literal_count(k,arcs,pad)==g
                literal_tests+=1
            t=Fraction(g*p**k*prod(d for _,_,d in arcs),factorial(n))
            assert to_residue(t*factorial(k),p)==signed%p
            count_tests+=1
            positive+=signed>0
            negative+=signed<0
    print(f"{count_tests} exact grouped counts; {literal_tests} literal labelled counts; "
          f"{positive} positive and {negative} negative signed coefficients")


if __name__=="__main__":
    run()
