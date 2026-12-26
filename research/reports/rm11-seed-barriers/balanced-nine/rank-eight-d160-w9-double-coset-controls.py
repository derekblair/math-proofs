#!/usr/bin/env python3
"""Independently enumerate all completions of the six-point binary circuit."""
from collections import Counter, defaultdict
from itertools import combinations

X={0,1,2,4,8,15}
W=set(range(16))
supports=set()
def add_shape(opposite,inside):
    freq=Counter(a^b for a in opposite for b in inside)
    mask=sum(1<<x for x,c in freq.items() if c>=2)
    a=mask
    while True:
        supports.add(a)
        if not a:
            break
        a=(a-1)&mask
for ys in combinations(W,3):
    add_shape(ys,X)
for ys in combinations(W,2):
    for x in W-X:
        add_shape(ys,X|{x})
assert len(supports)==4137
H=Counter()
for ys in combinations(set(range(128))-X,3):
    U=sorted(X|set(ys))
    freq=Counter(a^b for a,b in combinations(U,2))
    groups=defaultdict(set)
    for d,c in freq.items():
        if d>=16 and c>=2:
            groups[d>>4].add(d)
    n=len(groups)
    total=sum(map(len,groups.values()))
    H[n,total]+=1
    if n==1:
        Q=next(iter(groups.values()))
        assert sum(1<<(d&15) for d in Q) in supports
    elif n>1:
        assert n==3 and total==3
        a,b,c=(next(iter(S)) for S in groups.values())
        assert a^b^c==0
assert sum(H.values())==295240
print("masked subsets by size:",sorted(Counter(a.bit_count() for a in supports).items()))
print("completion histogram:",sorted(H.items()))
