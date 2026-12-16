"""Geometry-only exclusive-pair forcing for missing PG(2,3) lines."""
from itertools import product
from functools import cache
from collections import Counter
coord=[v for v in product(range(3),repeat=3) if next((x for x in v if x),0)==1]
assert len(coord)==13
lies=lambda p,l:sum(x*y for x,y in zip(coord[p],coord[l]))%3==0
p_lines=[sum(1<<l for l in range(13) if lies(p,l)) for p in range(13)]
all_l=(1<<13)-1
off=[[p for p in range(13) if not lies(p,l)] for l in range(13)]
def maxcomp(S,l):
    T=S^(1<<l)
    O=off[l]
    rem=set(O);z=0
    while rem:
        p=rem.pop();stk=[p];count=0
        while stk:
            u=stk.pop();count+=1
            q={v for v in rem if not(T&~(p_lines[u]|p_lines[v]))}
            rem-=q;stk+=sorted(q)
        z=max(z,count)
    return z
@cache
def peel(S):
    if not S:return 0
    while S:
        L=next((l for l in range(13) if (S>>l&1) and maxcomp(S,l)>=6),-1)
        if L<0:return S
        S^=1<<L
    return 0
stats=Counter()
for S in range(1<<13):
    stats[S.bit_count(),peel(S).bit_count()]+=1
for n in range(14):
    print(n,[(j,stats[n,j]) for j in range(n+1) if stats[n,j]])
assert stats[3,0]==286 and stats[4,0]==702 and stats[4,4]==13
