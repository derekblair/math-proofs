#!/usr/bin/env python3
from collections import Counter
from pathlib import Path
import importlib.util
import json
import random
import sys

F=Path(__file__).with_name("rank-eight-d160-prefix-affine-orbits.py")
spec=importlib.util.spec_from_file_location("orbits",F)
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
A=[0,1,2,4,8,16,32,64,57,86,115,124]
G=mod.aut(A,[1]*10+[-1,-1])
def odd(x):return x.bit_count()%2
def span(xs):
    Q={0}
    for x in xs:Q|={a^x for a in Q}
    return Q
def normal_transport(g):
    cols=[g[1<<i]^g[0] for i in range(7)]
    back=[sum(odd(q&x)<<i for i,x in enumerate(cols)) for q in range(128)]
    assert len(set(back))==128
    return [back.index(q) for q in range(128)]
T=[normal_transport(g) for g in G]
keys=[tuple(map(int,r.split())) for r in Path(sys.argv[1]).read_text().splitlines()]
all_orbits=[]
hist=Counter()
for i,X in enumerate(keys,1):
    assert len(span(x^X[0] for x in X))==4
    good={n for n in range(1,128) if all(not odd(n&(x^X[0])) for x in X)}
    assert len(good)==31
    stab=[(g,t) for g,t in zip(G,T) if tuple(sorted(g[x] for x in X))==X]
    remain=set(good)
    while remain:
        first=min(remain)
        orb={t[first] for g,t in stab}
        assert first in orb and orb<=remain
        for g,t in stab:
            n=t[first]
            H={x for x in range(128) if not odd(first&(x^X[0]))}
            assert {g[x] for x in H}=={x for x in range(128) if not odd(n&(x^X[0]))}
        all_orbits.append((i,sorted(orb)))
        hist[len(orb)]+=1
        remain-=orb
assert sum(len(z) for i,z in all_orbits)==837
print('normal orbits',len(all_orbits),'sizes',sorted(hist.items()))
with open(sys.argv[2],"w") as f:
    json.dump(all_orbits,f,separators=(',',':'))
    print(file=f)

rng=random.Random(102316)
cx=0
loose=0
for i in range(420):
    j,xs=rng.choice(all_orbits);X=keys[j-1];n=rng.choice(xs)
    p=[x for x in range(128) if odd(n&(x^X[0]))==0 and x not in X]
    avail=rng.sample(p,7+i%6);known=avail[:i%5]
    from itertools import combinations
    expected=any(len(span(x^X[0] for x in (*X,*known,*more)))==64
                  for more in combinations(avail[len(known):],5-len(known)))
    weak=len(span(x^X[0] for x in (*X,*avail)))==64 and len(avail)>=5
    assert not expected or weak
    observed=weak and len(span(x^X[0] for x in (*X,*known))).bit_length()-1+5-len(known)>=6
    assert expected==observed
    loose+=weak and not observed
    cx+=expected
print('affine rank/availability controls',420,'feasible',cx,'rank-budget refinements',loose)

nonterminal=0
cases=0
while cases<2000:
    i,xs=rng.choice(all_orbits);X=keys[i-1];n=rng.choice(xs)
    points=[x for x in range(128) if odd(n&(x^X[0]))==0 and x not in X]
    more=rng.sample(points,5)
    F=(*X,*more)
    if len(span(x^X[0] for x in F))!=64:continue
    def doubled(xs):
        c=Counter(a^b for a,b in combinations(xs,2))
        return {q for q,v in c.items() if v>=2}
    D=doubled(F)
    for k in range(6):
        P=(*X,*more[:k])
        rank=len(span(x^X[0] for x in P)).bit_length()-1
        assert rank+5-k>=6
        if rank==k+1:
            assert doubled(P)==D
            nonterminal+=k<5
    cases+=1
print('saturated relation controls',cases,'valid nonterminal saturations',nonterminal)
