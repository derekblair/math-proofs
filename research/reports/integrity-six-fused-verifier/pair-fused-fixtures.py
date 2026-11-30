#!/usr/bin/env python3
"""Generate deterministic replay posets, each with an explicit twin pair."""
import random

rng=random.Random(1352361)
for n in range(10,26):
    for case in range(160):
        # 0 and 1 are incomparable and have identical other relations.
        p=[0,0]+[sum(1<<j for j in range(2,i) if rng.randrange(4)==0)
                  |(3 if rng.randrange(2) else 0) for i in range(2,n)]
        for i in range(n):
            for j in range(i):
                if p[i]>>j&1:p[i]|=p[j]
        print(0,0,case,*p)
# Exercise the GMP path using a neutral pair inside a chain.
p=[(1<<i)-1 for i in range(34)]
p[17]^=1<<16
print(0,0,0,*p)
