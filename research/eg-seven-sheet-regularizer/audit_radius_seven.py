#!/usr/bin/env python3
"""Check literal witnesses produced by the exploratory radius-seven solver."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json,sys

def fixed():
    weights=[1,1,2,2,1,29]
    gains=[0,0,0,1,1,5]
    initial={}
    v=4
    for (a,b),w,r in zip(combinations(range(4),2),weights,gains):
        P=[a]+list(range(v,v+w-1))+[b];v+=w-1
        for i,(p,q) in enumerate(zip(P,P[1:])):
            for t in range(7):
                z=r if i==w-1 else 0
                key=tuple(sorted((7*p+t,7*q+(t+z)%7)))
                assert key not in initial
                initial[key]=None
    assert v==34
    return initial
BASE=fixed()
@lru_cache(maxsize=2048)
def validate(k,terms,cycle):
    assert k in [4,8,16,32] and len(cycle)==len(set(cycle))==k
    assert all(0<=j<238 for j in cycle)
    assert len({v for a,b,q in terms for v in [a,b]})==2*len(terms)
    edge={}
    for a,b,q in terms:
        assert 4<=a<b<34 and 0<=q<7
        for j in range(7):
            u,v=7*a+j,7*b+(j+q)%7
            assert u<v and (u,v) not in BASE and (u,v) not in edge
            edge[u,v]=((a,b,q),j)
    changed=[]
    for a,b in zip(cycle,cycle[1:]+cycle[:1]):
        key=tuple(sorted((a,b)))
        assert key in BASE or key in edge
        if key in edge:changed.append(edge[key])
    assert {o for o,j in changed}==set(terms)
    return tuple(changed)

def normrow(row):
    k,T,C=row
    return k,tuple(tuple(t) for t in T),tuple(C)

def check(q):
    mode,bundle=q
    C=[validate(*normrow(q)) for q in bundle]
    if mode=='anchor-intersection':
        assert all(len({p for p,i in seq})==len(seq) for seq in C)
        P=set.intersection(*[{o for o,s in seq}for seq in C])
        assert len(P)<=1
    elif mode=='exact-hit':
        # Enumerate exactly one removal in each translated copy of one hard cycle.
        strict=[set(o for o,s in seq)for seq in C if len({p for p,i in seq})==len(seq)]
        assert strict
        P=set.intersection(*strict)
        if len(P)<2:return
        seed=next(seq for seq in C if len({p for p,i in seq})==len(seq))
        F=[{(o,(i+t)%7) for o,i in seq if o in P} for seq in C for t in range(7)]
        if any(not f for f in F):return
        anchor=[tuple((o,(i+t)%7) for o,i in seed if o in P) for t in range(7)]
        def hunt(remaining,D,orbits):
            if not remaining:return all(D&f for f in F) and len(orbits)>=2
            for q in remaining[0]:
                if hunt(remaining[1:],D|{q},orbits|{q[0]}):return True
            return False
        assert not hunt(anchor,set(),set())
    else:raise AssertionError(mode)
    return mode

if __name__=='__main__':
    counts=Counter()
    for i,line in enumerate(open(sys.argv[1])):
        assert line.endswith('\n')
        q=json.loads(line)
        counts[check(q)]+=1
    print('radius-seven larger witnessed clauses verified',dict(counts))
