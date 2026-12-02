#!/usr/bin/env python3
from itertools import permutations,product
from collections import Counter
FAMILIES={'path':[(0,1),(1,2),(2,3)], 'star':[(0,1),(0,2),(0,3)]}
def words(h):
    E=[(a,b) for a in range(h) for b in range(a+1,h)]
    F=sum(1<<i for i,(a,b) in enumerate(E) if b==a+1)
    S=[i for i in range(len(E)) if not F>>i&1]
    H=[sum((q.index(a)>q.index(b))<<i for i,(a,b) in enumerate(E)) for q in permutations(range(h))]
    for t in range(1<<len(S)):
        w=F+sum((t>>j&1)<<i for j,i in enumerate(S))
        if any((w^q).bit_count()>w.bit_count() for q in H):continue
        A=[[0]*h for _ in range(h)]
        for j,(u,v) in enumerate(E):A[u][v]=w>>j&1;A[v][u]=1-A[u][v]
        yield w,A
if __name__=="__main__":
    for h in (4,5,6):
        for w,A in words(h):print(h,w)
