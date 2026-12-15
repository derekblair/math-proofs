#!/usr/bin/env python3
from pathlib import Path
from collections import Counter
from itertools import combinations
import hashlib
import json

p=Path(__file__).with_name('NONODD-682.json').read_bytes()
assert hashlib.sha256(p).hexdigest()=='02e5acdb2bb5793f8cc8dd2e3d306d4e2bbdb60464e87b84c02fb59894eb4b48'
edges=[tuple(x) for x in json.loads(p)]
S=set(edges)
assert len(edges)==len(S)==682
assert all(0<=u<v<256 and (u^v).bit_count()==1 for u,v in S)
N=[set() for _ in range(256)]
for u,v in S:
    N[u].add(v)
    N[v].add(u)
assert Counter(map(len,N))=={5:172,6:84}
assert all(len(N[u]&N[v])<=1 for u,v in combinations(range(256),2))
hist=Counter()
for i,j in combinations(range(8),2):
    for x in range(256):
        if x>>i&1 or x>>j&1:
            continue
        u=x^(1<<i)
        v=x^(1<<j)
        w=u^(1<<j)
        hist[sum(e in S for e in ((x,u),(x,v),(u,w),(v,w)))]+=1
assert hist=={1:295,2:12,3:1485}
print('682 edges, minimum degree 5, no C4; exactly 12 even squares')
