"""Check canonical-support representatives under a small linear group."""
from itertools import combinations, permutations, product
from collections import defaultdict
from functools import reduce
from operator import xor

G = [tuple(sum(((x>>i)&1)<<p[i] for i in range(3)) for x in range(8))
     for p in permutations(range(3))]
keys_full = defaultdict(set)
keys_left = defaultdict(set)
total = 0
for k in range(2,7):
    for support in combinations(range(8),k):
        for signs in product((0,1),repeat=k):
            total += 1
            record = tuple(zip(support,signs))
            imgs = [tuple(sorted((g[x],sgn) for x,sgn in record)) for g in G]
            # Support first, not interleaved signed lexicographic order.
            key = min(imgs,key=lambda a:(tuple(x for x,_ in a),tuple(v for _,v in a)))
            prefix_ok = all(support[:d] <= tuple(sorted(g[x] for x in support[:d]))
                            for g in G for d in range(1,k//2+1))
            sh = reduce(xor,support[:k//2],0)
            if prefix_ok:
                keys_left[key].add(sh)
            if support==tuple(x for x,_ in key):
                assert prefix_ok
                keys_full[key].add(sh)
assert keys_left.keys()==keys_full.keys()
assert all(len(shards)==1 for shards in keys_full.values())
old = sum(map(len,keys_left.values()))
new = sum(map(len,keys_full.values()))
print("signed correction records",total)
print("exact signed orbits",len(keys_full))
print("old per-residue canonical keys",old)
print("new per-residue canonical keys",new)
