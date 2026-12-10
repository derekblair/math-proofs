#!/usr/bin/env python3
"""Independent raw census of pressure-2 supports, using bitset tests."""
import sys,hashlib
from pathlib import Path
from itertools import combinations
from collections import Counter
p=Path(sys.argv[1])
b=p.read_bytes()
assert hashlib.sha256(b).hexdigest()=='c79d47a87419ef28f413f926ecb1aa441907df96e4581c38f5ee3f0e3116a7b4'
seq=list(map(int,b.split()))
assert len(seq)==333395 and seq[:2]==[17547,8]
odd=frozenset(x for x in range(256) if x.bit_count()%2)
edges=tuple(frozenset(x^1<<j for j in range(8)) for x in range(256))
d2=tuple(frozenset(x^u^v for u,v in combinations((1<<j for j in range(8)),2)) for x in range(256))
hist=Counter()
found=set()
for i in range(17547):
   k=2+19*i
   assert seq[k]==18
   code=set(seq[k+1:k+19]); assert len(code)==18 and all(0<=x<256 for x in code)
   assert all((a^b).bit_count()>=3 for a,b in combinations(code,2))
   n=18-len(code&odd)
   hist[n]+=1
   if n!=9:continue
   for t in (0,1):
      S=frozenset(x^t for x in code)
      E=S-odd; O=S&odd
      available=odd-S-set().union(*(edges[x] for x in E))
      for x in available:
         if len(O&d2[x])==1:found.add(bytes(sorted(S|{x})))
assert hist=={6:36,7:584,8:5656,9:9483,10:1653,11:121,12:14}
h=hashlib.sha256()
for s in sorted(found):h.update(s)
print('supports',len(found),'sorted-concatenation sha256',h.hexdigest())
assert len(found)==80472
