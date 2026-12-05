#!/usr/bin/env python3
"""Validate and emit the four cited odd-square inputs for a radius replay."""
from pathlib import Path
from collections import Counter
import json
from check_controls import local_graph

E,Q=local_graph(8)
allowed=set(E)
sources=[]
for p in ('sources.json','type-b-sources.json'):
    sources.extend(json.loads(Path(p).read_text()))
assert len(sources)==4 and len({tuple(map(tuple,a)) for a in sources})==4
for j,a in enumerate(sources):
    S={tuple(e) for e in a}
    assert len(S)==len(a)==682 and S<=allowed
    assert all(len(q&S) in (1,3) for q in Q)
    d=[0]*256
    for x,y in S:
        d[x]+=1;d[y]+=1
    h=[Counter(d[x] for x in range(256) if x.bit_count()%2==z) for z in (0,1)]
    type_a={4:1,5:84,6:43}
    type_b={5:87,6:40,7:1}
    assert h==[type_a,type_a] if j<2 else h==[type_b,type_a]
print(len(sources))
for a in sources:
    print(len(a))
    for e in a:
        print(*e)
