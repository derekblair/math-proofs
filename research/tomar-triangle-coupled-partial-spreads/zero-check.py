#!/usr/bin/env python3
from itertools import combinations,permutations
from pathlib import Path
import json,sys
E=tuple(combinations(range(8),2))
C=[3,5,9]
seen=set()
for i,l in enumerate(Path(sys.argv[1]).read_text().splitlines()):
    t=json.loads(l); absent={}
    for k,c in enumerate(C):
        row=t['rectangleCodes'][k]
        for l in range(2):
            for d in [c,15^c]:
                absent[d,l]=set()
        for p in range(4):
            a,b=E[(row>>(5*p))&31]
            absent[c,p//2].update((a,b));absent[15^c,p%2].update((a,b))
    assert all(len(v)==4 for v in absent.values())
    n=[]
    for c in C:
        d=[p for p in absent if p[0] not in (c,15^c)]
        assert len(d)==8
        n.append(sum(all(z not in absent[p] for p,z in zip(d,q)) for q in permutations(range(8))))
    assert all(n)
    print(f'{i+24}: '+" ".join(map(str,n)))
