#!/usr/bin/env python3
"""Exact bounded signed gap forms; no total-unimodularity promise."""
from fractions import Fraction as Q
from importlib import import_module
from itertools import permutations
from math import factorial
from random import Random
import sys

w=import_module("rank-windows");r=w.r
base=w.base
sat=import_module("saturation")


def forms(d,R):
    result={}
    M=1
    for u,L,U in R:
        u=tuple(u)
        if len(u)!=d:raise ValueError("bad row length")
        M=max(M,*map(abs,u))
        if u in result:
            a,b=result[u]
            L=max(a,L);U=min(b,U)
        result[u]=(L,U)
    return [(u,*result[u]) for u in sorted(result)],M


class Fiber(w.Fiber):
    def __init__(self,p,order,C,R,M):
        self.d=len(order)+1
        self.F=r.polynomials(p,order,C)
        self.N=sum(s*m for s,_,m in self.F)
        self.M=M;D=self.N
        self.alpha=(0,)*self.d # only a feasibility flag for the literal evaluator
        R=[(u,max(-M*D,L),min(M*D,U)) for u,L,U in R]
        if any(L>U for _,L,U in R):
            self.alpha=None
            return
        self.tests=tuple(z for u,L,U in R for z in ((u,False,U+M*D),(u,True,M*D-L)))
        self.scale=Q((-1)**(D+self.d+len(self.tests)))
        for s,_,m in self.F:self.scale*=Q(factorial(m),factorial(s)**m)
        self.norm=None

    def mass(self,a,u,rev):
        total=sum(a)
        b=sum(x*y for x,y in zip(u,a))+self.M*total
        return 2*self.M*total-b if rev else b

    def residue(self,p):
        if self.alpha is None:return 0
        if self.norm is None:
            self.make_columns()
            self.norm=sat.Saturate(self.A)
        z=len(self.tests)
        beta=[m for _,_,m in self.F]+[p-1]*self.d+[b for _,_,b in self.tests]+[p-1]*z
        assert all(0<=b<p for b in beta)
        W=self.norm.eval(beta,self.W)*self.scale
        return W.numerator*pow(W.denominator,-1,p)%p


def exact_count(p,A,R):
    n=len(p)
    A=tuple(sorted(set(A)))
    if any(not 0<=i<n for i in A):raise ValueError("anchor outside input")
    p=r.closure(p);R,M=forms(len(A)+1,R)
    C=base.components(base.hasse(p),sum(1<<a for a in A))
    Fs=[Fiber(p,o,C,R,M) for o in r.perm_orders(p,A)]
    used=1;rs=[]
    for prime in r.small_primes(max(n,2*M*n),n+1):
        rs.append((sum(y.residue(prime) for y in Fs)%prime,prime))
        used*=prime
        if used>factorial(n):break
    return r.crt(rs)[0]


def brute(p,h,R):
    v=0
    for seq in permutations(range(len(p))):
        if any(p[a]>>b&1 for i,a in enumerate(seq) for b in seq[i+1:]):continue
        a=[0]*(h+1);j=0
        for b in seq:
            if b<h:j+=1
            else:a[j]+=1
        if all(L<=sum(x*y for x,y in zip(u,a))<=U for u,L,U in R):
            v+=1
    return v


def replay():
    rng=Random(1871125)
    pos=res=0
    for h in (2,3):
        for sz in [(1,2),(2,2),(1,1,2)]:
            for _ in range(20):
                p,C=r.make_poset(rng,h,sz)
                R=[]
                for j in range(1+rng.randrange(4)):
                    u=[rng.randrange(-2,3) for j in range(h+1)]
                    L,U=sorted((rng.randrange(-7,8),rng.randrange(-7,8)))
                    R.append((u,L,U))
                R,M=forms(h+1,R)
                Fs=[Fiber(p,a,C,R,M) for a in r.perm_orders(p,tuple(range(h)))]
                value=brute(p,h,R)
                n=len(p)
                prod=1;rs=[]
                for prime in r.small_primes(max(n,2*M*n),n+1):
                    v=sum(f.literal(prime) for f in Fs)%prime
                    assert v==value%prime
                    res+=1
                    prod*=prime;rs.append((v,prime))
                    if prod>factorial(n):break
                assert r.crt(rs)[0]==value
                pos+=int(value>0)
    # The first three gap totals must all be 1/2 over the reals.
    # The remaining gap can take the last half, but the integer fibre is empty.
    T=[((1,1,0,0),1,1),((0,1,1,0),1,1),((1,0,1,0),1,1)]
    assert all(L<=sum(x*Q(1,2) for x in a)<=U for a,L,U in T)
    assert brute([0]*5,3,T)==0
    print("bounded signed-gap posets 120 positive",pos,"prime checks",res,"plus a non-TU hole fixture")

if __name__=="__main__":
    if len(sys.argv)==2:
        import json
        with open(sys.argv[1]) as f:x=json.load(f)
        print(exact_count(x["predecessors"],x["anchors"],x["constraints"]))
    else:replay()
