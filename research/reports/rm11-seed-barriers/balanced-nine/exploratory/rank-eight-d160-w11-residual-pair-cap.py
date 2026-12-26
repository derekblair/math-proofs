#!/usr/bin/env python3
from pathlib import Path
from runpy import run_path
p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
res=run_path(str(p/'rank-eight-d162-w8-residual-exact.py'))['res']
a=(2,2,-1,2,-1,2)
b=(-1,2,2,-1,-1,2)
J,R=res(18,4)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
for q in J:
    for j in range(12):
        x,y=sorted(min(t,29-t) for t in (q+j,q+11-j))
        if x>=9:assert a[q-4]+b[x-9]+b[y-9]>=0
L=max(dot(a,v) for v in R)
V=solve(29,9,28,11)
S=[v for v in V if not v[2] or L+dot(b,v)-b[2]>=0]
assert L==119 and len(V)==75 and len(S)==18
assert min(3*v[0]+2*(v[1]+v[2]) for v in S)==61
print("Every remaining short-shelf profile requires at least 61 pairs if nine-site sides have >=3 and sizes ten and eleven have >=2.")
