#!/usr/bin/env python3
"""Exact Hasse-vertex-integrity counter; input is a JSON list of predecessor masks.

Predecessor masks may contain only generating edges; closure is computed.
This reference algorithm prioritizes a finite deterministic FPT route,
not practical performance at large parameter sizes.
"""
from fractions import Fraction
from functools import lru_cache
from importlib import import_module
from math import factorial
import json
import sys

util=import_module("replay")
moment=import_module("moments")
prime_moment=import_module("modular-moments")


def hasse(p):
    n=len(p)
    up=[0]*n
    for v,m in enumerate(p):
        for u in range(n):
            if m>>u&1:up[u]|=1<<v
    G=[0]*n
    for v,m in enumerate(p):
        for u in range(n):
            if m>>u&1 and not up[u]&m:
                G[u]|=1<<v
                G[v]|=1<<u
    return G


def components(G,removed):
    full=(1<<len(G))-1
    todo=full^removed
    ans=[]
    while todo:
        x=todo&-todo
        todo^=x
        live=[x.bit_length()-1]
        for v in live:
            N=G[v]&todo
            todo^=N
            while N:
                x=N&-N
                N^=x
                live.append(x.bit_length()-1)
        ans.append(tuple(live))
    return ans


def modulator(G):
    n=len(G)
    for width in range(1,n+1):
        for s in range(1,width+1):
            @lru_cache(None)
            def choose(removed,left):
                C=components(G,removed)
                wrong=next((c for c in C if len(c)>s),None)
                if wrong is None:return removed,C
                if not left:return None
                for v in wrong[:s+1]:
                    ans=choose(removed|1<<v,left-1)
                    if ans is not None:return ans
            ans=choose(0,width-s)
            if ans is not None:
                B,C=ans
                return tuple(i for i in range(n) if B>>i&1),C
    raise ArithmeticError("nonempty graph has no vertex-integrity witness")


class AnchorFiber:
    def __init__(self,p,order,C):
        self.D=len(order)+1
        self.F=util.polynomials(p,order,C)
        d=self.D;F=self.F
        self.N=sum(s*m for s,_,m in F)
        self.columns=[];self.weights=[];self.lookup={}
        q=len(F)
        for t,(s,M,_) in enumerate(F):
            for a in util.tuples_sum(d,s):
                self.lookup[t,a]=len(self.columns)
                self.columns.append(tuple(int(i==t) for i in range(q))+a)
                self.weights.append(M.get(a,0))
        for j in range(d):
            self.lookup[-1,j]=len(self.columns)
            self.columns.append((0,)*q+tuple(int(i==j) for i in range(d)))
            self.weights.append(1)
        self.scale=Fraction((-1)**(self.N+d))
        for s,_,m in F:
            self.scale*=Fraction(factorial(m),factorial(s)**m)
        self.trials={}
        self.prime_trial=None

    def residue(self,p,direct_limit=None,use_modular=True):
        if not self.F:return 1
        C,W=self.columns,self.weights
        F=self.F;d=self.D
        alloc=util.allocation(d,[s for s,_,_ in F],[m for _,_,m in F],[p-1]*d)
        path=[self.lookup[t] for t,m in sorted(alloc.items()) for _ in range(m)]
        if use_modular:
            if self.prime_trial is None:
                self.prime_trial=prime_moment.PrimeTransport(C,1)
            try:
                residue=self.prime_trial.mod(path,W,p)
            except moment.Unforced:
                pass
            else:
                z=self.scale
                return residue*z.numerator*pow(z.denominator,-1,p)%p
        trials=3 if direct_limit is None else direct_limit
        for depth in range(1,trials+1):
            if depth not in self.trials:self.trials[depth]=moment.Transport(C,depth)
            try:
                result=self.trials[depth].at(path,W)
                break
            except moment.Unforced:
                continue
        else:
            if direct_limit is not None:
                raise moment.Unforced("direct verification depth exhausted")
            result=moment.evaluate(C,path,W)
        q=self.scale*result
        return q.numerator*pow(q.denominator,-1,p)%p


def exact_count(p,known=None,direct_limit=None,use_modular=True):
    n=len(p)
    if n<2:return 1
    p=util.closure(p)
    A,C=modulator(hasse(p)) if known is None else known
    if not A:
        nums=[len(util.perm_orders(p,t)) for t in C]
        q=Fraction(factorial(n))
        for x,t in zip(nums,C):q*=Fraction(x,factorial(len(t)))
        assert q.denominator==1
        return q.numerator
    fibers=[AnchorFiber(p,seq,C) for seq in util.perm_orders(p,A)]
    N=1;out=[]
    for prime in util.small_primes(n,n+1):
        out.append((sum(F.residue(prime,direct_limit,use_modular) for F in fibers)%prime,prime))
        N*=prime
        if N>factorial(n):break
    v,m=util.crt(out)
    assert m>factorial(n)
    return v


if __name__=="__main__":
    args=[a for a in sys.argv[1:] if a!="--rational"]
    if len(args)==1:
        with open(args[0]) as f: data=json.load(f)
        print(exact_count(data,use_modular="--rational" not in sys.argv))
    else:
        # Independent validity of separator search on all small order DAGs.
        import itertools
        checks=0
        for n in range(1,6):
            E=list(itertools.combinations(range(n),2))
            for mask in range(1<<len(E)):
                p=[0]*n
                for i,(a,b) in enumerate(E):
                    if mask>>i&1:p[b]|=1<<a
                G=hasse(util.closure(p))
                A,C=modulator(G)
                w=len(A)+max((len(c) for c in C),default=0)
                oracle=min(r.bit_count()+max((len(c) for c in components(G,r)),default=0)
                           for r in range(1<<n))
                assert w==oracle
                checks+=1
        p=[2|8|32,0,2,0,8,0,32]
        C=[(1,2),(3,4),(5,6)]
        observed=exact_count(p,((0,),C),direct_limit=3)
        assert observed==util.ideal_count(util.closure(p))
        actual=modulator(hasse(util.closure(p)))
        assert actual==((0,),C),actual
        assert exact_count(p)==observed
        assert exact_count(p,use_modular=False)==observed
        print("integrity oracle comparisons",checks,"nontrivial discovered-anchor count",observed)
