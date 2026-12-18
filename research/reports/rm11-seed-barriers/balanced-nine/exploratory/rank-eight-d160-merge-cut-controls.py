#!/usr/bin/env python3
"""Differential test for quotienting equal and complementary subset-count cuts."""
from collections import defaultdict
from itertools import combinations
from random import Random

rng=Random(5087)
found=0
for it in range(600):
    width=rng.randint(3,12)
    A=(1<<width)-1
    needed=rng.randrange(width+1)
    U=set(sum(1<<i for i in x) for x in combinations(range(width),needed))
    G={}
    raw=[]
    for _ in range(rng.randrange(40)):
        K=rng.randrange(A+1)
        F=A^K
        counts=set(range(max(0,needed-F.bit_count()),min(K.bit_count(),needed)+1))
        allow={v for v in counts if rng.randrange(5)}
        raw.append((K,allow))
        if F<K:K,F,allow=F,K,{needed-i for i in allow}
        G[K]=G.get(K,set(range(needed+1)))&allow
    X={u for u in U if all((u&k).bit_count() in c for k,c in raw)}
    Y={u for u in U if all((u&k).bit_count() in c for k,c in G.items())}
    assert X==Y
    found+=bool(Y)
    if not Y:continue
    plus=minus=0
    for k,c in G.items():
        m,M=min(c),max(c)
        if not M:minus|=k
        if m==k.bit_count():plus|=k
        if m==needed:minus|=A^k
        if M==needed-(A^k).bit_count():plus|=A^k
    assert all((u&plus)==plus and not u&minus for u in Y)
assert found>0
print('600 exhaustive quotient and propagation controls;',found,'nonempty systems')
