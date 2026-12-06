#!/usr/bin/env python3
"""Independently regenerate every literal stencil membership and cut cap."""
from itertools import permutations
from pathlib import Path
import sys
code=[[]]+[[(a,b)] for a in range(5) for b in range(5) if abs(a-b)<=1]
code += [[(a,a+1),(a+1,a)] for a in range(4)]
ids={frozenset(x):i for i,x in enumerate(code)}
def upper(x):
    return frozenset(s for s in x if not any(s!=t and s[0]<=t[0] and s[1]<=t[1] for t in x))
V={}
for row in Path(sys.argv[1]).read_text().splitlines():
    j,x,*c=row.split()
    if j=='4':V[int(x,16)]=list(map(int,c))
assert len(V)==9011
minima=[]
for x in sorted(V,key=lambda t:(t.bit_count(),t)):
    if not any(m&x==m for m in minima):minima.append(x)
assert len(minima)==201
caps={g:[set() for _ in range(16)] for g in minima}
for x,c in V.items():
    g=next(g for g in reversed(minima) if x&g==g)
    print(f'{x:x}',f'{g:x}')
    for m,c0 in enumerate(c):caps[g][m].update(code[c0])
print('END')
for g in minima:print(f'{g:x}',*[f'{ids[upper(q)]:x}' for q in caps[g]])
print('literal lower/upper cohort identities:',len(V),len(minima),file=sys.stderr)
