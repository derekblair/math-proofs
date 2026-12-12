#!/usr/bin/env python3
"""Independent axis and S4 verification of literal conditioned four-mark endpoints."""
from itertools import permutations,combinations_with_replacement
from pathlib import Path
import sys
from audit_v import decode,transform

def replay(path):
    a=[int(l.split()[0],16) for l in Path(path).read_text().splitlines()]
    P=list(permutations(range(4)))
    assert len(a)==len(set(a))==160
    variants=[(f,[sum(1<<transform(x,p) for x in decode(f)) for p in P]) for f in a]
    assert all(max(sum(i//8==p for i in decode(f)) for p in range(8))==8 and
               max(sum(i%8==v for i in decode(f)) for v in range(8))<8 for f in a)
    assert all(f==min(rel) for f,rel in variants)
    comps=0
    for (f,_),(g,rel) in combinations_with_replacement(variants,2):
        assert all(f&h for h in rel)
        comps+=len(rel)
    assert comps==309120
    print('PASS 160 correct V-only endpoint orbits;',comps,'relative comparisons; zero disjoint')

if __name__=='__main__':
    replay(sys.argv[1])
