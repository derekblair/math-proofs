from itertools import permutations
from collections import defaultdict
from sys import stdin
Q=defaultdict(int)
basis=(0,1,2,4,8)
support=[x for x in range(16) if (5-2*x.bit_count())%3]
G=[]
for t,*u in permutations(basis):
    L=[x^t for x in u]
    M=[sum(((x&a).bit_count()&1)<<i for i,a in enumerate(L)) for x in range(16)]
    assert all(M[x] in support for x in support)
    G.append((t,M))
for line in stdin:
    p,q,s,*counts=map(int,line.split())
    choices=[]
    for t,M in G:
        a=[0]*16
        for x,v in zip(support,counts):a[M[x]]=v
        y,sg=(M[q],s*(1-2*((q&t).bit_count()&1))) if p else (0,-1)
        choices.append((p,y,sg,*(a[x] for x in support)))
    Q[min(choices)]+=1
assert len(Q)==5 and sum(Q.values())==150
for q,n in sorted(Q.items()):print(*q,n)
