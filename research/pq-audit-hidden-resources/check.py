#!/usr/bin/env python3
"""Exact audit resource checks: finite-code supports and rooted samplers."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

def rs(q,n,k):
    return {tuple(sum(a*pow(x,j,q) for j,a in enumerate(p))%q for x in range(n))
            for p in product(range(q),repeat=k)}

def subgroup(C,B):
    return {c for c in C if all(c[i]==0 for i in range(len(c)) if i not in B)}

def sidekey(q,C,A):
    n=len(next(iter(C))); B=set(range(n))-A
    K={tuple((a+b)%q for a,b in zip(x,y))
       for x in subgroup(C,A) for y in subgroup(C,B)}
    return {c: min(tuple((a+b)%q for a,b in zip(c,x)) for x in K) for c in C}

def tree_dist(q,C,parent):
    n=len(parent); children=[[] for _ in parent]
    for i,v in enumerate(parent):
        if i: children[v].append(i)
    def down(v):
        return {v}.union(*(down(ch) for ch in children[v]))
    cut=[None]+[sidekey(q,C,down(v)) for v in range(1,n)]
    table=[{} for _ in parent]
    for c in C:
        for v in range(n):
            key=() if v==0 else cut[v][c]
            val=(c[v],tuple(cut[ch][c] for ch in children[v]))
            table[v].setdefault(key,Counter())[val]+=1
    def sample(v,prev):
        ctr=table[v][prev]; den=sum(ctr.values())
        out=Counter()
        for (z,states),num in ctr.items():
            child_dists=[sample(ch,s) for ch,s in zip(children[v],states)]
            for rows in product(*(d.items() for d in child_dists)):
                key=[(v,z)]; pr=F(num,den)
                for (sub,p) in rows: key.extend(sub);pr*=p
                out[tuple(sorted(key))]+=pr
        return out
    d={tuple(v for _,v in w):p for w,p in sample(0,()).items()}
    assert d=={c:F(1,len(C)) for c in C}
    return cut

def controls():
    code_count=cuts=trees=0
    rng=Random(32)
    for n in range(2,6):
        for k in range(1,n):
            C=rs(5,n,k);code_count+=1
            for z in range(1,n):
                for s in combinations(range(n),z):
                    A=set(s); state=sidekey(5,C,A)
                    assert len(set(state.values()))==5**min(k,n-k,len(A),n-len(A))
                    rep={}
                    # This is independent of computing the quotient via shortened subcodes:
                    # a compatible pair of projections must share its quotient state.
                    for c in C:
                        a=tuple(c[i] for i in range(n) if i in A)
                        b=tuple(c[i] for i in range(n) if i not in A)
                        for sig in ((0,a),(1,b)):
                            assert rep.setdefault(sig,state[c])==state[c]
                    cuts+=1
            for i in range(6):
                tree_dist(5,C,[-1]+[rng.randrange(j) for j in range(1,n)]);trees+=1
    # Degenerate non-MDS control: a singleton-supported row in an arbitrary code.
    C={(a,b,b,c) for a,b,c in product(range(3),repeat=3)}
    tree_dist(3,C,[-1,0,1,1]); trees+=1
    # Actual exact support bound and coordinate-cover spanning controls.
    for n,k in ((5,3),(6,3),(7,4)):
        p=11
        for f in range(k):
            for b in combinations(range(n),f):
                B=set(b)
                J=[i for i in range(n) if i not in B][:k-f]
                for i in J:
                    A=B|(set(J)-{i})
                    poly=lambda x: __import__('functools').reduce(lambda y,a:y*(x-a)%p,A,1)
                    assert sum(poly(x)!=0 for x in range(n))==n-k+1
                    assert [poly(j)!=0 for j in J]==[j==i for j in J]
    assert 12*(64-12)==624
    assert (8*comb(64,4)+comb(11,4)-1)//comb(11,4)==15404
    print('RS field code/decomposition fixtures:',code_count,cuts)
    print('Exact rooted samplers, including non-MDS:',trees)
    print('Support diagonal-basis, path sum and seed incidence controls passed.')

if __name__=='__main__':
    controls()
