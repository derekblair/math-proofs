#!/usr/bin/env python3
"""Check actual observed one-mark transfer supports and cut-edge preservation."""
from itertools import combinations, product
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text().splitlines()
assert [list(map(int, x.split()[2:3])) for x in s[:5]]==[[3],[23],[177],[1553],[14963]]
A={int(t.split()[6]) for t in s if t.startswith('ONE ')}
B={int(t.split()[6]) for t in s if t.startswith('TWO ')}
assert len(A)==16 and len(B)==100
P=tuple(combinations(range(4),2))
check=0
for a,b,r in product(A,A,(0,1)):
    hs=[i for i in range(1,6) if (a&b)&(1<<i) and r in P[i]]
    ts=[(i,j) for i,j in product(range(6,9),repeat=2) if i!=j and a>>i&1 and b>>j&1]
    assert hs or ts,(a,b,r)
    check+=1
for a,b in product(A,B):
    assert a&b&62 or any(i!=j and a>>i&1 and b>>j&1 for i,j in product(range(6,9),repeat=2))
print(check,'cut-mark support triples and',len(A)*len(B),'all-internal support pairs verified in finite catalogue')
