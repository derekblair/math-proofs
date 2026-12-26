#!/usr/bin/env python3
"""Exact cover-poset check of serving-node semantics and planning counts."""
from collections import Counter
from itertools import product
from functools import reduce
from operator import and_

def cap_fixture(r,g):
    masks={sum(1<<j for j in range(r) if j%k==a) for k in (1,2,4) for a in range(k)}
    masks.discard(0)
    states=set()
    for A in masks:
        sufs=[0]
        for j in reversed(range(r)):
            if A>>j&1:sufs.append(sufs[-1]|(1<<j))
        states.update(sum(v<<(i*r) for i,v in enumerate(V)) for V in product(sufs,repeat=g))
    states.remove(0)
    L=sorted(states,key=lambda X:(-X.bit_count(),X))
    parent={}; weights=Counter()
    # Distinct-order literal search for the upper covers of each state.
    for i,v in enumerate(L):
        W=[]
        for u in reversed(L[:i]):
            if (u&v)==v and all((w&u)!=w for w in W):W.append(u)
        parent[v]=W
    for j in range(r*g):
        seen={v for v in L if v>>j&1}
        meet=reduce(and_,seen)
        m=j%r
        subset=reduce(and_,[a for a in masks if a>>m&1])&~((1<<m)-1)
        assert meet==subset<<((j//r)*r) and meet in states
        stack=[meet]; anc=set()
        while stack:
            v=stack.pop()
            if v in anc:continue
            anc.add(v);stack.extend(parent[v])
        assert anc==seen
        weights.update(anc)
    all_weight=sum(weights[u] for pre in parent.values() for u in pre)
    first=all_weight-sum(weights[min(P)] for P in parent.values() if P)
    best=all_weight-sum(max(map(weights.get,P)) for P in parent.values() if P)
    E=sum(map(len,parent.values()))
    wraps=E-len(L)+1
    return len(L),E,wraps,sum(weights.values()),first,best
small=cap_fixture(5,2)
print("small fixture (states, covers, wraps, ancestors, lexicographic, optimal):",small)
large=cap_fixture(31,2)
print("r31 width-two fixture (same counters):",large)
assert large[2]==2510 and large[4]>large[5]
