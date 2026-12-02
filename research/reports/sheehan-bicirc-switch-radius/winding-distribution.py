#!/usr/bin/env python3
"""Check the full winding-one distance/component distribution independently."""
from collections import Counter
from itertools import combinations
from math import comb, gcd
import importlib.util
from pathlib import Path
from sys import argv

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def exact_formula(m):
    D=Counter()
    for k in range((m+2)//3,m+1):
        for t in range(k+1):
            a=m*binom(k,t)*binom(k,m-k-t)
            q,r=divmod(a,k)
            assert r==0
            if q:
                D[k,t,t or gcd(k,2)] = q
    return D

def fib_lucas(n):
    f=[0,1]
    for k in range(n):f.append(f[-1]+f[-2])
    return f[n],f[n-1]+f[n+1]

def validate_formulas(m):
    D=exact_formula(m)
    near=min(k for (k,t,c),v in D.items() if c==1)
    near_count=sum(v for (k,t,c),v in D.items() if c==1 and k==near)
    F,L=fib_lucas(m)
    T=2 if m%3==0 else -1
    total=sum(v for (k,t,c),v in D.items() if c==1)
    assert (near,near_count)==(m//2,m if m%2 else m*near+2*(m%4==2))
    assert total==m*F+(L-T)//2

def brute(m):
    allowed=tuple(combinations((-1,0,1,2),2))
    rr=[0]*m
    last=[max((j-r)%m for r in (-1,0,1,2)) for j in range(m)]
    dying=[[j for j in range(m) if last[j]==i] for i in range(m)]
    e=[]
    C=Counter()
    script=Path(__file__).with_name("replay.py")
    spec=importlib.util.spec_from_file_location("replay",script)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    def search(i,k,t,w):
        if w>m:return
        if i==m:
            if w==m:
                C[k,t,mod.components(m,e)]+=1
            return
        for r,s in allowed:
            a,b=(i+r)%m,(i+s)%m
            if rr[a]==2 or rr[b]==2:continue
            rr[a]+=1
            rr[b]+=1
            if all(rr[j]==2 for j in dying[i]):
                e.extend(((i,a),(i,b)))
                search(i+1,k+int(r>0)+int(s>0),t+int(r!=-1),w+r+s+1)
                del e[-2:]
            rr[a]-=1
            rr[b]-=1
    search(0,0,0,0)
    assert C==exact_formula(m), (m,C,exact_formula(m))
    print(m,sum(C.values()),sum(v for (k,t,c),v in C.items() if c==1),len(C))

if __name__=="__main__":
    for m in range(4,70):validate_formulas(m)
    for m in range(4,int(argv[1])+1 if len(argv)>1 else 14):brute(m)
