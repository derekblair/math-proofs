#!/usr/bin/env python3
"""Literal square and local degree controls; the theorem itself is analytic."""
from itertools import combinations
from pathlib import Path
from random import Random
import json
from check_controls import local_graph

def defect_map(n):
    E,Q=local_graph(n)
    stars={e:0 for e in E}
    for j,s in enumerate(Q):
        for e in s:
            stars[e]|=1<<j
    return E,Q,stars

rng=Random(825)
E,Q,B=defect_map(8)
assert len(Q)==1792 and len(E)==1024
assert all(z.bit_count()==7 for z in B.values())
one_two=0
# Full one/two-toggle support spectrum, constructive low-weight witnesses.
for e,f in combinations(E,2):
    assert (B[e]^B[f]).bit_count() in (12,14)
    one_two+=1
# Stars at one vertex attain precisely the listed weights.
star_checks=0
for v in range(256):
    L=[tuple(sorted((v,v^(1<<i)))) for i in range(8)]
    for mask in range(256):
        x=0
        for i,e in enumerate(L):
            if mask>>i&1:
                x^=B[e]
        assert x.bit_count()==mask.bit_count()*(8-mask.bit_count())
        star_checks+=1
# Test the formula independently by recomputing literal square parities
# on perturbed true odd seeds. Also verify starting edge counts and no
# addable edge without using vertex degrees.
fixtures=0
for es in json.loads(Path('sources.json').read_text()):
    S={tuple(e) for e in es}
    assert len(S)==len(es)==682 and S<=set(E)
    assert all((len(q&S)&1)==1 for q in Q)
    for e in set(E)-S:
        assert any(e in q and len(q&S)==3 for q in Q)
    for r in range(1,6):
        for _ in range(120):
            D=set(rng.sample(E,r))
            T=S^D
            x=0
            for e in D:
                x^=B[e]
            assert x==sum(1<<j for j,q in enumerate(Q) if len(T&q)%2==0)
            fixtures+=1
print('Q8 full pairs',one_two,'vertex star controls',star_checks,
      'independent literal perturbed cube controls',fixtures)
