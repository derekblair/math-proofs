#!/usr/bin/env python3
"""Exact indexing and singular-parameter tests, not a generic ODE generator."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random


def generic_coefficient(j,a,b):
    return F(sum((-1)**h*comb(a,j-h)*comb(b,h)
                 for h in range(j+1) if h<=b and j-h<=a),j+1)


def leading(j,a,b):
    return (j-2)*(a-b)*(a+b-j-2)*(j+1)*(j+2)


def recurrence_series(m,a,b):
    r=[generic_coefficient(i,a,b) for i in range(min(m,3)+1)]
    for j in range(3,m):
        bad=(j-2)*(a-b)*(a+b-j-2)
        A=leading(j,a,b)
        assert A!=0
        x=bad*((a-b)*(j+1)*r[j]+(j-1-a-b)*j*r[j-1])
        r.append(x/A)
    assert all(x==generic_coefficient(j,a,b) for j,x in enumerate(r))
    return sum(r,F())


def interpolate0(xs):
    out=F()
    for x,v in xs:
        c=F(1)
        for y,_ in xs:
            if x!=y: c*=F(-y,x-y)
        out+=c*v
    return out


def eval_singular(a,b):
    # Per-variable beta degree of leading coefficient is 2; curve exponents 1,3
    m=a+b
    D=3*m
    pts=[]
    singular=False
    for j in range(3,m):
        singular|=leading(j,a,b)==0
    skipped=0
    z=0
    while len(pts)<=D:
        z+=1
        x,y=a+z,b+z**3
        if any(leading(j,x,y)==0 for j in range(3,m)):
            skipped+=1
            continue
        pts.append((z,recurrence_series(m,x,y)))
    target=sum((generic_coefficient(j,a,b) for j in range(m+1)),F())
    assert interpolate0(pts)==target
    return singular,skipped


def mul(a,b):
    out=defaultdict(F)
    for x,u in a.items():
        for y,v in b.items():
            out[tuple(w+z for w,z in zip(x,y))]+=u*v
    return dict(out)


def rand_poly(d,rng):
    return {tuple(rng.randrange(3) for _ in range(d)):F(rng.randrange(-4,6),rng.randrange(1,6))
            for _ in range(rng.randrange(1,6))}


def factorial_placement(d,forms,ns,J):
    # direct complete diagonal equation after rationally indexing its exponents
    choose=max(1,max((max(m) for p in [*forms,J] for m in p if m),default=0))
    Z=(0,)*d
    x=({Z:F(1)},)
    for p,ex in zip(forms,ns):
        q=p.copy()
        q[Z]=q.get(Z,F())-1
        by=[{Z:F(1)}]
        for _ in range(ex):
            by.append(mul(by[-1],q))
        y=[defaultdict(F) for _ in range(len(x)+ex)]
        for i,v in enumerate(x):
            for k,w in enumerate(by):
                for mon,c in mul(v,w).items():
                    y[i+k][mon]+=comb(ex,k)*c
        x=tuple(dict(t) for t in y)
    for j,p in enumerate(x):
        prod_poly=mul(J,p)
        want=sum((c*F(1,prod(m+1 for m in mon)) for mon,c in prod_poly.items()),F())
        stretched=(j+1)*choose
        # multiply reversed stretched monomial by each L(y_i); only
        # the unique multi-index bringing all powers to stretched survives.
        built=defaultdict(F)
        for mon,c in p.items():
            for nu,b in J.items():
                exp=tuple(stretched-m-t for m,t in zip(mon,nu))
                assert min(exp,default=0)>=0
                built[exp]+=c*b
        got=sum((c*F(1,prod(stretched-e+1 for e in pwr)) for pwr,c in built.items()),F())
        assert got==want
    return len(x)


def prod(xs):
    p=1
    for x in xs:p*=x
    return p


def main():
    rng=Random(772412)
    index=bad=special=0
    for a in range(8):
        for b in range(8):
            yes,skip=eval_singular(a,b)
            bad+=yes;special+=skip
    for z in range(100):
        d=rng.randrange(1,4)
        forms=[rand_poly(d,rng) for _ in range(rng.randrange(1,4))]
        index+=factorial_placement(d,forms,[rng.randrange(4) for _ in forms],rand_poly(d,rng))
    print(f'64 singular-curve recurrence queries, {bad} singular direct parameters, {special} skipped curve samples')
    print(f'100 independently reversed cube polynomial systems, {index} exact stretched diagonal coefficients')


if __name__=='__main__':
    main()
