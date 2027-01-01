#!/usr/bin/env python3
"""Exact count with a bounded set of marked inclusive rank windows."""
from fractions import Fraction
from functools import cache
from importlib import import_module
from math import factorial
from random import Random
from itertools import accumulate
import sys

r=import_module("replay")
g=import_module("moments")
base=import_module("count-integrity")


class Fiber:
    def __init__(self,p,order,C,windows):
        self.d=len(order)+1
        self.F=r.polynomials(p,order,C)
        self.N=sum(s*m for s,_,m in self.F)
        D=self.N;d=self.d
        self.low=[0]*(d+1)
        self.high=[D]*(d+1)
        self.low[d]=D
        self.high[0]=0
        tests=[]
        for j,x in enumerate(order,1):
            if x in windows:
                L,U=windows[x]
                a=max(0,L-j);b=min(D,U-j)
                self.low[j]=a;self.high[j]=b
                tests.extend(((j,False,b),(j,True,D-a)))
        self.tests=tuple(tests)
        S=[]
        z=0
        for lo,hi in zip(self.low,self.high):
            z=max(z,lo)
            if z>hi:
                self.alpha=None
                return
            S.append(z)
        self.alpha=tuple(y-x for x,y in zip(S,S[1:]))
        self.scale=Fraction((-1)**(D+d+len(tests)))
        for s,_,m in self.F:
            self.scale*=Fraction(factorial(m),factorial(s)**m)
        self.make_columns()

    def mass(self,a,j,rev):
        return sum(a[j:]) if rev else sum(a[:j])

    def make_columns(self):
        d=self.d;q=len(self.F);z=len(self.tests)
        A=[];W=[];U={}
        def put(k,v,w):
            U[k]=len(A);A.append(v);W.append(w)
        for t,(s,M,m) in enumerate(self.F):
            for a in r.tuples_sum(d,s):
                b=tuple(self.mass(a,j,rev) for j,rev,_ in self.tests)
                put((t,a),tuple(int(i==t) for i in range(q))+a+b+(0,)*z,M.get(a,0))
        for j in range(d):
            put((-1,j),(0,)*q+tuple(int(i==j) for i in range(d))+(0,)*(2*z),1)
        for j in range(z):
            unit=tuple(int(i==j) for i in range(z))
            put((-2,j),(0,)*(q+d)+unit+unit,-1)
            put((-3,j),(0,)*(q+d+z)+unit,1)
        self.A=tuple(A);self.W=tuple(W);self.U=U

    def path(self,p):
        D=self.N; d=self.d; F=self.F
        a=self.alpha
        assert a is not None and sum(a)==D and D<p
        co=r.allocation(d,[s for s,_,_ in F],[m for _,_,m in F],a)
        for j,v in enumerate(a):co[-1,j]=p-1-v
        for j,(i,rev,k) in enumerate(self.tests):
            u=k-self.mass(a,i,rev)
            assert 0<=u<p
            co[-2,j]=u;co[-3,j]=p-1-u
        seq=[self.U[key] for key,n in co.items() for _ in range(n)]
        beta=[0]*len(self.A[0])
        for j in seq: beta=[a+b for a,b in zip(beta,self.A[j])]
        assert beta==[m for _,_,m in F]+[p-1]*d+[t for *_,t in self.tests]+[p-1]*len(self.tests)
        return seq

    def literal(self,p):
        # Tiny independent occupancy replay, including the actual signed
        # complementary denominators (not replaced by their known constants).
        if self.alpha is None:return 0
        F=self.F;d=self.d
        vals=[factorial(i)%p for i in range(p)]
        inv=[pow(a,-1,p) for a in vals]
        def f(i,b,amp):
            if i==len(F):
                for x in b:amp=amp*inv[p-1-x]%p
                for j,rev,k in self.tests:
                    u=k-self.mass(b,j,rev)
                    if not 0<=u<p:return 0
                    amp=amp*(-1)**u*inv[u]*inv[p-1-u]%p
                return amp
            s,M,m=F[i]
            if not M:return 0
            out=0
            rows=list(M.items())
            for occ in r.tuples_sum(len(rows),m):
                alpha=list(b);y=amp
                for (a,c),k in zip(rows,occ):
                    for j,x in enumerate(a):alpha[j]+=x*k
                    y=y*pow(c,k,p)*inv[k]%p
                out=(out+f(i+1,alpha,y))%p
            return out
        X=self.scale*f(0,[0]*d,1)
        return X.numerator*pow(X.denominator,-1,p)%p

    def residue(self,p):
        if self.alpha is None:return 0
        if not self.F:return 1
        path=self.path(p)
        X=self.scale*g.evaluate(self.A,path,self.W)
        return X.numerator*pow(X.denominator,-1,p)%p


def exact_count(p,windows):
    p=r.closure(p);n=len(p)
    if any(not 0<=v<n or L>U for v,(L,U) in windows.items()):
        raise ValueError("invalid marked vertex or reversed window")
    if not p:return 1
    if not windows:return base.exact_count(p)
    G=base.hasse(p)
    A,C=base.modulator(G)
    A=tuple(sorted(set(A)|set(windows)))
    C=base.components(G,sum(1<<v for v in A))
    fibers=[Fiber(p,S,C,windows) for S in r.perm_orders(p,A)]
    N=1;out=[]
    for q in r.small_primes(n,n+1):
        out.append((sum(F.residue(q) for F in fibers)%q,q))
        N*=q
        if N>factorial(n):break
    return r.crt(out)[0]


def brute_rank(p,W):
    n=len(p)
    @cache
    def go(S):
        if S==0:return 1
        j=n-S.bit_count()+1
        return sum(go(S^(1<<v)) for v in range(n)
                   if S>>v&1 and not p[v]&S and
                   (v not in W or W[v][0]<=j<=W[v][1]))
    return go((1<<n)-1)

def replay():
    rng=Random(1871120)
    pos=mod=feas=0
    for h in range(1,4):
        for sizes in [(2,2),(2,3),(1,2,2),(1,3)]:
            for _ in range(15):
                p,C=r.make_poset(rng,h,sizes)
                n=len(p)
                W={j:tuple(sorted((rng.randrange(0,n+2),rng.randrange(0,n+2))))
                   for j in range(h) if rng.randrange(3)}
                F=[Fiber(p,S,C,W) for S in r.perm_orders(p,tuple(range(h)))]
                v=brute_rank(p,W)
                global_pairs=[];total=1
                for q in r.small_primes(n,n+1):
                    z=0
                    for f in F:
                        if f.alpha is not None:
                            f.path(q)
                            feas+=1
                        z+=f.literal(q)
                    assert z%q==v%q,(p,W,q,z,v)
                    global_pairs.append((z%q,q))
                    total*=q
                    mod+=1
                    if total>factorial(n):break
                assert r.crt(global_pairs)[0]==v
                pos+=1
    print("windowed posets",pos,"exact prime checks",mod,"constructive normal paths",feas)

if __name__=="__main__":
    if len(sys.argv)==2:
        import json
        with open(sys.argv[1]) as f:q=json.load(f)
        print(exact_count(q["predecessors"],{int(k):tuple(v) for k,v in q["windows"].items()}))
    else:
        replay()
        assert exact_count([0],{0:(1,1)})==1
        assert exact_count([0],{0:(2,2)})==0
