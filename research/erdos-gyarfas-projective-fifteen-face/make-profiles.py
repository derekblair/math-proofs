"""Append the exact vertices of a deliberately relaxed high-face profile box."""
from itertools import product
from pathlib import Path
import sys
K=(5,6,7,9,10,11,12,13,14,15)
caps=(7,15,12,10,15,15,10,15,15,15)
R=set()
for j in range(len(K)):
 for pick in product(*[(0,u) if i!=j else (0,) for i,u in enumerate(caps)]):
  r=15-sum(pick)
  if 0<=r<=caps[j]:R.add(pick[:j]+(r,)+pick[j+1:])
assert len(R)==42
import fileinput
for line in fileinput.input(files=(sys.argv[1],)):print(line,end='')
print(f'15 centered 0 surviving 0, {len(R)} relaxed extreme profiles')
for p in sorted(R):print(' '.join(str(k) for k,n in zip(K,p) for _ in range(n))+': 1')
