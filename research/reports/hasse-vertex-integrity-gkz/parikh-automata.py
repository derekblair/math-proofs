#!/usr/bin/env python3
"""Exact Parikh word counts from deterministic transition tables."""
from functools import lru_cache
from itertools import permutations, product
from importlib import import_module
from math import factorial, prod
from collections import defaultdict
import random

rat=import_module("rational-coefficients")


def mul(a,b):
    z=defaultdict(int)
    for u,x in a.items():
        for v,y in b.items():
            z[tuple(i+j for i,j in zip(u,v))]+=x*y
    return {a:c for a,c in z.items() if c}


def det(mat, zero):
    n=len(mat)
    out=defaultdict(int)
    for pi in permutations(range(n)):
        s=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
        f={zero:s}
        for i,j in enumerate(pi):
            if not f:
                break
            f=mul(f,mat[i][j])
        for a,c in f.items():
            out[a]+=c
    return {a:c for a,c in out.items() if c}


def count_dfa(table, accepts, sizes, *,start=0, backend="transport"):
    """Rows are states, columns are letters. Missing transitions are -1."""
    n=len(table); d=len(sizes)
    if n==0 or not 0<=start<n or any(not 0<=i<n for i in accepts):
        raise ValueError("invalid start, accept or state count")
    if any(len(row)!=d for row in table) or any(t< -1 or t>=n for row in table for t in row):
        raise ValueError("invalid table")
    if any(v<0 for v in sizes):
        raise ValueError("negative letter count")
    if not sum(sizes):
        return int(start in accepts)
    groups=defaultdict(list)
    for j,c in enumerate(sizes):
        if c:
            groups[tuple(row[j] for row in table)].append(c)
    ps=tuple(groups)
    target=tuple(sum(groups[t]) for t in ps)
    d=len(target); zero=(0,)*d
    factor=prod(factorial(sum(g))//prod(factorial(c) for c in g) for g in groups.values())
    mat=[[{zero:1} if i==j else {} for j in range(n)] for i in range(n)]
    for c,targets in enumerate(ps):
        unit=tuple(int(c==i) for i in range(d))
        for i,j in enumerate(targets):
            if j>=0:
                mat[i][j][unit]=-1
    denominator=det(mat,zero)
    num_mat=[[({zero:1} if i in accepts else {}) if j==start else mat[i][j]
              for j in range(n)] for i in range(n)]
    numerator=det(num_mat,zero)
    q=rat.coefficient(numerator,denominator,target,backend=backend)
    assert q.denominator==1 and q.numerator>=0
    return factor*q.numerator


def explicit(table, accepts, sizes, start=0):
    @lru_cache(None)
    def f(i,left):
        if not any(left):
            return int(i in accepts)
        ans=0
        for j,v in enumerate(left):
            if v and table[i][j]>=0:
                t=list(left)
                t[j]-=1
                ans+=f(table[i][j],tuple(t))
        return ans
    return f(start,tuple(sizes))


def replay():
    rng=random.Random(31211)
    total=0
    merged=0
    for _ in range(140):
        n=rng.randint(1,3); d=rng.randint(1,4)
        transformations=[tuple(rng.randrange(-1,n) for _ in range(n))
                         for _ in range(rng.randint(1,min(d,3)))]
        cols=rng.choices(transformations,k=d)
        table=tuple(zip(*cols))
        S=frozenset(i for i in range(n) if rng.randrange(2))
        start=rng.randrange(n)
        sizes=tuple(rng.randrange(3) for _ in range(d))
        e=explicit(table,S,sizes,start)
        a=count_dfa(table,S,sizes,start=start,backend="literal")
        assert a==e,(table,S,sizes,start,a,e)
        merged+=len({c for c,s in zip(cols,sizes) if s})<sum(bool(s) for s in sizes)
        total+=1
    assert count_dfa(((0,0,0),),{0},(1,1,0))==2
    assert count_dfa(((1,0),(0,1)),{0},(2,1),backend="literal")==3
    print(total,"DFA targets against independent DP;",merged,
          "with nontrivial alphabet compression; 1 actual rational transport call")

if __name__=="__main__":
    replay()
