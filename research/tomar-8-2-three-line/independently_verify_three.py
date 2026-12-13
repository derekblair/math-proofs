"""Direct exhaustive verification of the literal Tomar Problem 8.2 witness."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

raw = json.loads(Path(__file__).with_name("THREE-WITNESS.json").read_bytes())
V = 27
all_bits = (1 << V) - 1
mask = lambda S: sum(1 << i for i in S)
pts = set(range(V))
def block(xs):
    assert len(xs) == 3 and len(set(xs)) == 3 and set(xs) <= pts
    return mask(xs)
def round_(entries):
    assert len(entries) == 9
    r = tuple(map(block,entries))
    assert sum(r) == all_bits
    assert not any(u & v for u,v in combinations(r,2))
    return frozenset(r)

K = tuple(map(round_,raw["parallel"]))
assert len(K) == 13
H = Counter()
for trip in set.union(*(set(rd) for rd in K)):
    for u,v in combinations((i for i in pts if (trip >> i) & 1),2):
        H[tuple(sorted((u,v)))] += 1
assert len(H) == 351 and set(H.values()) == {1}
assert len(set.union(*(set(rd) for rd in K))) == 117

pg = [p for p in product(range(3),repeat=3) if next((t for t in p if t),0)==1]
labels = tuple(map(tuple,raw["labels"]))
assert sorted(labels)==sorted(pg)
normal = tuple(map(tuple,raw["lines"]))
assert len(normal)==3 and len(set(normal))==3 and all(n in pg for n in normal)
line = [{i for i,p in enumerate(labels) if sum(x*y for x,y in zip(p,n))%3==0} for n in normal]
assert all(len(L)==4 for L in line) and len(set.intersection(*line))==1

def lines_other(L):
    return [i for i in range(13) if i not in L]
O = [tuple(map(round_,resolution)) for resolution in raw["orthogonal"]]
assert len(O)==3 and all(len(resolution)==9 for resolution in O)
for ix,resolution in enumerate(O):
    targets = lines_other(line[ix])
    assert all(all(len(c & K[k])==1 for k in targets) for c in resolution)
    assert Counter(trip for c in resolution for trip in c)==Counter(
      trip for k in targets for trip in K[k])
for r,t in combinations(O,2):
    assert Counter(len(a & b) for a in r for b in t)=={0:27,1:54}

def gamma(L):
    out=[0]*V
    for k in L:
        for trip in K[k]:
            for u in pts:
                if (trip>>u)&1: out[u] |= trip ^ (1<<u)
    assert all(r.bit_count()==8 for r in out)
    return out

def component(adj):
    reach=1
    for _ in range(V):
        for i,r in enumerate(adj):
            if (reach>>i)&1: reach |= r
    return reach.bit_count()
assert [component(gamma(L)) for L in line] == [9,9,9]
print("PASS all 351 pairs, 13 main and 27 extra classes, three concurrent lines and 243 cross overlaps; Gamma component sizes from vertex 0: 9, 9, 9")
