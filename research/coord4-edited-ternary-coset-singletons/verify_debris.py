#!/usr/bin/env python3
"""Debris recovery replay. Requires sibling verify_nonparallel.py."""
from random import Random
from verify_nonparallel import (
    add, sub, negadd, affine_basis, flat, enumerate_flat, one_flat,
    assignments, discover_nonparallel, solve_nonparallel, T,
)

def select_disjoint(candidates):
    used=set(); selected=[]
    for y,basis,part in sorted(candidates,key=lambda p:(-len(p[2]),p[0])):
        if used & part:continue
        used|=part
        selected.append((y,basis,part))
    return selected,used

def sample_nonparallel_with_debris(B,Q0,seed=0):
    B=sorted(set(B)); BS=set(B)
    if not B:return [],set()
    rng=Random(seed); tested=set(); candidates=[]
    def at_anchor(a):
        F=sorted(x for x in B if negadd(a,x) in BS)
        FS=set(F)
        if len(F)<Q0:return None
        f=flat(F)
        if f:
            y,V=f
            return y,V,FS
        dirs={(0,)*len(a)}
        tried=set()
        for _ in range(36*max(1,len(B).bit_length())):
            t=sub(rng.choice(F),a)
            if t in tried:continue
            tried.add(t)
            if 2*(len(F)-sum(add(x,t) in FS for x in F))<len(F):dirs.add(t)
        _,V=affine_basis(sorted(dirs))
        Q=3**len(V)
        if Q<Q0 or Q>len(B):return None
        candidate=enumerate_flat(a,V)
        return (a,V,candidate) if candidate<=BS else None
    budget=20*((len(B)+Q0-1)//Q0)*max(1,len(B).bit_length())
    for _ in range(budget):
        a=rng.choice(B)
        if a in tested:continue
        tested.add(a)
        cand=at_anchor(a)
        if cand:candidates.append(cand)
    kept,covered=select_disjoint(candidates)
    return kept,BS-covered

def controls_debris():
    rng=Random(299155780)
    large=[one_flat(t,j) for j,t in enumerate([(2,2),(2,0),(0,2)])]
    X=set().union(*(c[2] for c in large))
    rubbish={(0,0,0,0,0,0),(0,0,0,0,1,2),(0,0,0,1,2,1),
             (0,0,1,2,1,1),(0,0,1,2,0,1)}
    B=X|rubbish
    # The earlier deterministic minimum-anchor method stops at the debris.
    assert discover_nonparallel(B,9,robust=False)[1]==B
    for rep in range(16):
        cand,tail=sample_nonparallel_with_debris(B,9,seed=rep)
        assert tail==rubbish
        assert {frozenset(p[2]) for p in cand}=={frozenset(p[2]) for p in large}
        a=tuple(rng.randrange(3) for _ in range(6))
        b=rng.choice(sorted(rubbish)); C=[T(a,b)]
        assert solve_nonparallel([a],B,C,cand,batch=3,controls=True)==(a,b,C[0])

    # Actual transversal line cliques are verified subsets but cannot block
    # a larger true flat under size-ordered greedy selection.
    sparse=[one_flat((j,),j) for j in range(3)]
    B2=set().union(*(p[2] for p in sparse))
    who=assignments(B2,sparse)
    triples={frozenset((a,b,negadd(a,b))) for a in B2 for b in B2
             if who[a]!=who[b] and negadd(a,b) in B2}
    assert len(triples)==9
    blockers=[]
    for line in triples:
        a,V=flat(line)
        blockers.append((a,V,line))
    keep,covered=select_disjoint(blockers+sparse)
    assert len(keep)==3 and covered==B2
    assert all(len(piece[2])==9 for piece in keep)
    print("arbitrary debris: 16 output-sensitive recoveries with tail-only witnesses; 9 transversal blockers lose in greedy order")

if __name__=='__main__':controls_debris()
