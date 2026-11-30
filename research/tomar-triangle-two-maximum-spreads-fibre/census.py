#!/usr/bin/env python3
"""Small fixed-0022 diagonal screen; no exterior or geometry search."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import hashlib,json,sys
E=list(combinations(range(8),2));H=Counter();raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='dc9dc9e40a2850462c18e5b0fb16aa8e75902cad54a29e380013f2e5ca4888f9'
for i,x in enumerate(raw.splitlines()):
    z=json.loads(x);C=z['rectangleCodes']
    out=[]
    for axis in range(3):
        u,v=[q for q in range(3) if axis!=q]
        domain=[]
        for a,b in product(range(2),repeat=2):
            idx=[(u,a),(u,3-a),(v,b),(v,3-b)]
            if len({z for j,k in idx for z in E[(C[j]>>(5*k))&31]})==8:
                domain.append(sum(1<<(4*j+k) for j,k in idx))
        out.append(domain)
    alive=sum(bool(b) for b in out)
    tested=sum(any((x&y).bit_count()<=1 for x in out[j] for y in out[k]) for j,k in combinations(range(3),2))
    H[(alive,tested)]+=1
    if tested:print(i,*map(len,out))
assert sum(H.values())==112204
print('SUMMARY',sorted(H.items()))
