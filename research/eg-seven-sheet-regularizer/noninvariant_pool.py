#!/usr/bin/env python3
"""Construct the exact legal shifted-orbit universe after unary exclusions."""
from itertools import combinations
from sys import argv
from shape_replay import graph, validate
import json

g=int(argv[1]); assert g in (3,5)
weights,gains=[1,1,2,2,1,29],[1,1,g]
with open(argv[2]) as f:
    rows=[json.loads(l) for l in f]
supports=list(validate(rows,weights,gains))
assert all(len(s)==1 for s in supports)
blocked={s[0] for s in supports}
assert len(blocked)==len(supports)
F=graph(weights,gains,())
for a,b in combinations(range(4,34),2):
    for shift in range(7):
        if (7*a,7*b+shift) not in F and (a,b,shift) not in blocked:
            print(a,b,shift)
