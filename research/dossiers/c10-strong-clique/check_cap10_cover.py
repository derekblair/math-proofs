"""Exact six-vertex-cover routing for the degree-10 upper bound.

The paper proof reduces any violation to a labelled internal graph and
nonnegative degree shortfalls. Only the lower bounds on each common
outside-neighbor set are used. No search over actual outside neighbors
or compatibility solver is needed.
"""
from itertools import combinations, permutations
from collections import Counter

def vectors(n, limit):
    if n == 0:
        yield ()
        return
    for r in range(limit+1):
        for v in vectors(n-1, limit-r):
            yield (r,)+v

pairs = list(combinations(range(6), 2))
cycles = [tuple(zip((s,)+q,q+(s,))) for s in range(2)
          for q in permutations(range(s+1,6),4) if q[0]<q[-1]]
assert len(cycles) == 72
fail = Counter()
win = 0
for m in range(6):
 for inside in combinations(pairs,m):
    inside=set(inside)
    d=[sum(i in e for e in inside) for i in range(6)]
    cc=[C for C in cycles if all(tuple(sorted(e)) not in inside for e in C)]
    for r in vectors(6,5-m):
        debit=[a+b for a,b in zip(d,r)]
        if any(all(x>=j for j,x in enumerate(sorted(7-max(debit[i],debit[j]) for i,j in C),1)) for C in cc):
            win+=1
        else:
            fail[m]+=1
            if fail[m]==1: print("first fail",m,sorted(inside),r)
assert not fail and win == 37730
print('degree-10 six-cover configurations:',win,'all have a certified cycle route')
