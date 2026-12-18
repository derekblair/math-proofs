#!/usr/bin/env python3
from collections import Counter
S=[16*i for i in range(1,8)]+[1,2,4,8]
T=[80,32,33,114,115,20,69,118,71,55,40,9,58,11,75,124,125,29,110,94]
P=S+[128+x for x in T]
assert len(P)==len(set(P))==31 and all(0<=x<256 for x in P)
M=[min(n,31-n)for y in range(1,256) for n in [sum((x&y).bit_count()&1 for x in P)]]
assert min(M)==11
N=[sum((x&15)==y for x in T) for y in range(16)]
assert N==[2,1,1,1,1,1,1,2,1,1,1,2,1,2,2,0]
print('terminal four-zero-cell witness cut',min(M),'cut histogram',sorted(Counter(M).items()))
