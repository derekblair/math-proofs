#!/usr/bin/env python3
"""Radical-half orbit cover for higher nine-site correction counts."""
from pathlib import Path
from runpy import run_path
import sys
M=run_path(str(Path(__file__).with_name('rank-eight-d160-size9-radical-capacity.py')))
T,k,e,s,cap=map(int,sys.argv[1:])
assert T in (11,13,15) and e in (3,15,63) and s in (-1,1) and 0<=cap<=min(k,T-k)
v=[0]*128
for x in (0,1,2,4,8,16,32,64):v[x]=1
v[e]=s
a=[(1-z)%3-1 for z in M['H'](v)]
A=M['H'](a)
if max(A)>-min(A):a=[-z for z in a];A=[-x for x in A]
peak=A.index(min(A));w=sum(bool(x) for x in a)
need=2*k+2*(w-(51+3*T))//3
for (r,h),U in sorted(M['score'](k,a).items()):
    if U<need:continue
    # Stabilizer of the signed template and distinguished peak.
    if any(not ((e>>i^e>>j)&1) and not ((peak>>i^peak>>j)&1) and (r>>i&1) and not (r>>j&1) for i in range(1,7) for j in range(i)):
        continue
    print(T,k,e,s,min(cap,(U-need)//4),r,h)
