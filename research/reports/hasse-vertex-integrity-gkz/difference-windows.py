#!/usr/bin/env python3
"""Interval rank differences with the same exact normal GKZ backend."""
from importlib import import_module
from fractions import Fraction
from itertools import permutations
from math import factorial
from random import Random
import sys

w=import_module("rank-windows")
base=w.base
r=w.r


def feasible(d,D,windows):
    # Constraints on S[j]-S[i]. S[0]=0, S[d]=D.
    edges=[(i+1,i,0) for i in range(d)]+[(0,d,D),(d,0,-D)]
    for i,j,L,U in windows:
        if L>U:return None
        edges.extend(((i,j,U),(j,i,-L)))
    S=[0]*(d+1) # implicit zero-edge super-source
    for _ in range(d+1):
        updated=False
        for i,j,c in edges:
            a=S[i]+c
            if S[j]>a:
                S[j]=a;updated=True
        if not updated:
            a=tuple(y-x for x,y in zip(S,S[1:]))
            assert min(a)>=0 and sum(a)==D
            return a
    return None


class Fiber(w.Fiber):
    def __init__(self,p,order,C,windows,differences):
        self.d=len(order)+1
        self.F=r.polynomials(p,order,C)
        self.N=sum(s*m for s,_,m in self.F)
        D=self.N;d=self.d
        ix={v:k for k,v in enumerate(order,1)}
        forms=[(0,ix[v],L-ix[v],U-ix[v]) for v,(L,U) in windows.items()]
        for a,b,L,U in differences:
            i,j=ix[a],ix[b]
            d0=j-i
            L-=d0;U-=d0
            if i>j:i,j,L,U=j,i,-U,-L
            forms.append((i,j,L,U))
        intervals=[]
        tests=[]
        for i,j,L,U in forms:
            L=max(0,L);U=min(D,U)
            if i==j:
                if L>0 or U<0:
                    self.alpha=None
                    return
                continue
            intervals.append((i,j,L,U))
            tests.extend((((i,j),False,U),((i,j),True,D-L)))
        self.tests=tuple(tests)
        self.alpha=feasible(d,D,intervals)
        if self.alpha is None:return
        self.scale=Fraction((-1)**(D+d+len(tests)))
        for s,_,m in self.F:
            self.scale*=Fraction(factorial(m),factorial(s)**m)
        self.make_columns()

    def mass(self,a,interval,rev):
        i,j=interval
        u=sum(a[i:j])
        return sum(a)-u if rev else u


def exact_count(p,windows,differences):
    p=r.closure(p);n=len(p)
    marks=set(windows)
    intervals={}
    for a,b,L,U in differences:
        if L>U:raise ValueError("reversed difference bounds")
        marks.update((a,b))
        if a>b:a,b,L,U=b,a,-U,-L
        if (a,b) in intervals:
            l,u=intervals[a,b]
            L=max(L,l);U=min(U,u)
        intervals[a,b]=(L,U)
    if any(v<0 or v>=n for v in marks):raise ValueError("invalid mark")
    if any(L>U for L,U in windows.values()):raise ValueError("reversed windows")
    if any(L>U for L,U in intervals.values()):return 0
    differences=[(a,b,L,U) for (a,b),(L,U) in intervals.items()]
    if not n:return 1
    if not marks:return base.exact_count(p)
    G=base.hasse(p)
    A,C=base.modulator(G)
    A=tuple(sorted(set(A)|marks))
    C=base.components(G,sum(1<<v for v in A))
    fibers=[Fiber(p,S,C,windows,differences) for S in r.perm_orders(p,A)]
    M=1;out=[]
    for q in r.small_primes(n,n+1):
        out.append((sum(F.residue(q) for F in fibers)%q,q))
        M*=q
        if M>factorial(n):break
    return r.crt(out)[0]


def brute(p,W,D):
    n=len(p)
    z=0
    for order in permutations(range(n)):
        rank={v:i+1 for i,v in enumerate(order)}
        if any(not L<=rank[x]<=U for x,(L,U) in W.items()):continue
        if any(not L<=rank[b]-rank[a]<=U for a,b,L,U in D):continue
        if any(p[a]>>b&1 for i,a in enumerate(order) for b in order[i+1:]):continue
        z+=1
    return z


def replay():
    rng=Random(1871060)
    cases=checks=paths=positive=0
    for h in range(2,4):
        for sizes in [(2,2),(1,3),(1,1),(1,2)]:
            for it in range(16):
                p,C=r.make_poset(rng,h,sizes)
                n=len(p)
                W={}
                D=[]
                if it%3==0:W={rng.randrange(h):(1,n-1)}
                # Generate diverse satisfiable, inconsistent and signed ranges.
                for _ in range(1+rng.randrange(3)):
                    a,b=rng.sample(range(h),2)
                    span=2+n if it%4==0 else n
                    L,U=sorted((rng.randrange(-span,span+1),rng.randrange(-span,span+1)))
                    D.append((a,b,L,U))
                value=brute(p,W,D)
                positive+=int(value>0)
                fibers=[Fiber(p,S,C,W,D) for S in r.perm_orders(p,tuple(range(h)))]
                M=1;rs=[]
                for prime in r.small_primes(n,n+1):
                    expect=sum(f.literal(prime) for f in fibers)%prime
                    for f in fibers:
                        if f.alpha is not None:
                            f.path(prime);paths+=1
                    assert expect==value%prime,(p,W,D,prime,expect,value)
                    checks+=1
                    rs.append((expect,prime))
                    M*=prime
                    if M>factorial(n):break
                assert r.crt(rs)[0]==value
                cases+=1
    assert exact_count([0],{},[(0,0,0,0)])==1
    assert exact_count([0],{},[(0,0,-2,-1)])==0
    assert exact_count([0,0],{},[(0,1,0,1),(1,0,2,3)])==0
    print("difference windows",cases,"positive",positive,"prime checks",checks,"constructive paths",paths)


if __name__=="__main__":
    if len(sys.argv)==2:
        import json
        with open(sys.argv[1]) as f: q=json.load(f)
        print(exact_count(q["predecessors"],{int(i):tuple(v) for i,v in q.get("windows",{}).items()},q.get("differences",[])))
    else:replay()
