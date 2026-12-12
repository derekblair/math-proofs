#!/usr/bin/env python3
"""Independent literal check of the Wilson/capacity GKZ reduction, not a Weyl backend."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import factorial, gcd
from random import Random

def tuples_sum(n,s):
    if n==1:
        yield (s,)
        return
    for i in range(s+1):
        for tail in tuples_sum(n-1,s-i):
            yield (i,)+tail

def closure(p):
    p=list(p)
    for i in range(len(p)):
        for j in range(len(p)):
            if p[j]>>i&1:p[j]|=p[i]
    assert all(not (x>>i&1) for i,x in enumerate(p))
    return p

def perm_orders(p,I):
    return [seq for seq in permutations(I)
            if all(not (p[a]>>b&1) for i,a in enumerate(seq) for b in seq[i+1:])]

def ideal_count(p):
    @cache
    def f(S):
        if not S:return 1
        return sum(f(S^(1<<i)) for i,a in enumerate(p) if S>>i&1 and not a&S)
    return f((1<<len(p))-1)

def polynomials(p, anchor, components):
    d=len(anchor)+1
    assert set(anchor).isdisjoint({x for C in components for x in C})
    assert set(anchor)|{x for C in components for x in C}==set(range(len(p)))
    F=Counter()
    for C in components:
        size=len(C)
        L={v:1+max((j for j,u in enumerate(anchor) if p[v]>>u&1),default=-1) for v in C}
        U={v:min((j for j,u in enumerate(anchor) if p[u]>>v&1),default=d-1) for v in C}
        M=Counter()
        for w in perm_orders(p,C):
            for j in product(range(d),repeat=size):
                if any(a>b for a,b in zip(j,j[1:])):continue
                if not all(L[v]<=a<=U[v] for v,a in zip(w,j)):continue
                occ=tuple(j.count(x) for x in range(d))
                s=factorial(size)
                for x in occ:s//=factorial(x)
                M[occ]+=s
        F[size,tuple(sorted(M.items()))]+=1
    return tuple((s,dict(f),m) for (s,f),m in sorted(F.items()))

def multiply(P,Q):
    Z=defaultdict(int)
    for a,x in P.items():
        for b,y in Q.items():
            Z[tuple(i+j for i,j in zip(a,b))]+=x*y
    return Z

def integrator(d,F):
    R={(0,)*d:1}
    scale=1
    for s,M,m in F:
        for _ in range(m):R=multiply(R,M)
        scale*=factorial(s)**m
    total=0
    for k,c in R.items():
        for x in k:c*=factorial(x)
        total+=c
    v,r=divmod(total,scale)
    assert r==0
    return v

def direct_gkz(d,F,p, exact=False):
    # A has every degree-s monomial as a column; zero weights have no
    # nonzero contribution here. This expands unlabelled occupancy
    # vectors directly rather than multiplying the polynomial factors.
    fact=[factorial(i)%p for i in range(p)]
    inv=[pow(a,-1,p) for a in fact]
    N=sum(s*m for s,M,m in F)
    assert N<p
    def enum(i,b,amp):
        if i==len(F):
            for x in b:
                amp=amp*inv[p-1-x]%p
            return amp
        s,M,m=F[i]
        out=0
        terms=list(M.items())
        if not terms:return 0
        for occ in tuples_sum(len(terms),m):
            al=list(b)
            w=amp
            for (alpha,c),h in zip(terms,occ):
                w=w*pow(c,h,p)*inv[h]%p
                for j,a in enumerate(alpha):al[j]+=a*h
            assert max(al)<p
            out=(out+enum(i+1,al,w))%p
        return out
    Z=enum(0,[0]*d,1)
    m=Z*(-1)**(N+d)
    for s,_,h in F:m=m*fact[h]*pow(inv[s],h,p)%p
    return m%p

def allocation(d, sizes, mult, bounds):
    # Dense columns + coordinate slack, explicit constructive normality.
    b=list(bounds);out=Counter()
    if min(b)<0 or sum(b)<sum(s*m for s,m in zip(sizes,mult)):return None
    j=0
    for i,(s,m) in enumerate(zip(sizes,mult)):
        for _ in range(m):
            z=[0]*d
            for _ in range(s):
                while b[j]==0:j+=1
                b[j]-=1;z[j]+=1
            out[i,tuple(z)]+=1
    for j,x in enumerate(b):
        out[-1,j]=x
    for i,m in enumerate(mult):assert sum(c for (s,k),c in out.items() if s==i)==m
    for j,B in enumerate(bounds):
        assert out[-1,j]+sum(k[j]*v for (i,k),v in out.items() if i>=0)==B
    return out

def make_poset(r, h, sizes):
    C=[]
    n=h
    for sz in sizes:
        C.append(tuple(range(n,n+sz)))
        n+=sz
    top=list(range(n));r.shuffle(top)
    ix={v:i for i,v in enumerate(top)}
    p=[0]*n
    for component in [tuple(range(h)),*C]:
        for i,x in enumerate(component):
            for y in component[i+1:]:
                if r.randrange(3)==0:
                    if ix[x]<ix[y]:p[y]|=1<<x
                    else:p[x]|=1<<y
    for A in C:
        for a in range(h):
            for b in A:
                if r.randrange(3)==0:
                    if ix[a]<ix[b]:p[b]|=1<<a
                    else:p[a]|=1<<b
    return closure(p),C

def small_primes(lo,count):
    p=lo+1
    out=[]
    while len(out)<count:
        if p>1 and all(p%q for q in range(2,int(p**.5)+1)):out.append(p)
        p+=1
    return out

def crt(residues):
    x,M=0,1
    for y,p in residues:
        x+=M*((y-x)*pow(M,-1,p)%p)
        M*=p
    return x,M

def run():
    r=Random(187)
    nchecks=ordchecks=primechecks=capacity=0
    for _ in range(1150):
        d=r.randrange(1,7)
        s=[r.randrange(1,5) for _ in range(r.randrange(1,6))]
        m=[r.randrange(6) for _ in s]
        b=[r.randrange(30) for _ in range(d)]
        f=allocation(d,s,m,b)
        assert (f is not None)==(sum(b)>=sum(x*y for x,y in zip(s,m)))
        capacity+=1
    for h in range(4):
        for sizes in [(2,2,2),(1,2,3),(3,3),(1,1,2,2),(2,2,3)]:
            for _ in range(9):
                p,C=make_poset(r,h,sizes)
                d=h+1
                orders=perm_orders(p,list(range(h)))
                moduli=small_primes(len(p),5)
                es=0
                mod=[0]*len(moduli)
                for A in orders:
                    F=polynomials(p,A,C)
                    x=integrator(d,F)
                    es+=x;ordchecks+=1
                    for i,prime in enumerate(moduli):
                        y=direct_gkz(d,F,prime)
                        assert x%prime==y
                        mod[i]=(mod[i]+y)%prime
                        primechecks+=1
                    for prime in moduli:
                        assert allocation(d,[s for s,M,m in F],[m for s,M,m in F],[prime-1]*d)
                direct=ideal_count(p)
                assert es==direct and es<=factorial(len(p))
                primes2=small_primes(len(p),len(p)+1)
                residues=[(sum(direct_gkz(d,polynomials(p,A,C),q) for A in orders)%q,q)
                          for q in primes2]
                value,M=crt(residues)
                assert M>factorial(len(p)) and value==direct
                nchecks+=1
    print("capacity",capacity,"posets",nchecks,"anchor_orders",ordchecks,"explicit_prime_residues",primechecks)

if __name__=="__main__":run()
