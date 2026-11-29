"""Independent period-space classification and full-cube exact-symmetry controls."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re

def q(z):
    w = z.bit_count()
    return (w * (w-1) // 2) & 1

def flip(z, i):
    return z ^ ((3 << i) if ((z >> i) ^ (z >> (i+1))) & 1 else 0)

spaces = {frozenset([0])}
for rank in range(3):
    spaces = {h | frozenset(x ^ y for y in h)
              for h in spaces for x in range(1, 256)
              if x not in h and all(q(x ^ y) == 0 for y in h)}
assert all(len(h) == 8 for h in spaces)
def span(basis):
    h = {0}
    for x in basis:
        h |= {x ^ y for y in h}
    return frozenset(h)

bases = [(15,51,85), (15,51,195), (15,51,213)]
def typ(h):
    if any(x.bit_count() == 1 for x in h):
        return 'unit'
    if 255 in h:
        assert all(x.bit_count() % 2 == 0 for x in h)
        return 'even containing ones'
    if all(x.bit_count() % 2 == 0 for x in h):
        return 'even omitting ones'
    return 'odd unit-free'

counts = Counter(map(typ, spaces))
print('rank-three spaces:', len(spaces), '; counts:', dict(sorted(counts.items())))
for basis in bases:
    h = span(basis)
    reached = {h}
    frontier = [h]
    for k in frontier:
        for i in range(7):
            j = frozenset(flip(x, i) for x in k)
            if j not in reached:
                reached.add(j)
                frontier.append(j)
    assert reached == {k for k in spaces if typ(k) == typ(h)}
    print('coordinate-permutation orbit:', basis, len(reached))

script = Path(__file__).with_name('replay.js').read_text(encoding='utf-8')
witnesses = [json.loads(s) for s in re.findall(r'witness: (\[[0-9, -]+\])', script)]
assert len(witnesses) == len(bases)
def signed(n):
    return 1 - 2*(n&1)
def canonical(x, j):
    return signed((x % 2**j).bit_count())
def phase(x, y):
    return signed(sum((x >> j & 1) * (y % 2**j).bit_count() for j in range(8)))
for basis, witness, expected in zip(bases, witnesses, (1360,1360,1368)):
    h = span(basis)
    phases = {0:1}
    for v in basis:
        phases.update({u^v: s*phase(u,v) for u,s in list(phases.items())})
    reps = sorted({min(x^v for v in h) for x in range(256)})
    assert len(reps) == 32
    f, hole = {}, {}
    for y,a in zip(reps,witness):
        for v in h:
            f[y^v]=(a or 1)*phase(y,v)*phases[v]
            hole[y^v] = (a == 0)
    def edge(x, j):
        a=x%256
        b=a^(1<<j)
        if j==8:
            return 1 if hole[a] else -1
        return canonical(a,j)*f[a]*f[b]*signed((x>>8)*(hole[a]^hole[b]))
    edges = { (x,j):edge(x,j) for x in range(512) for j in range(9)}
    assert all(edges[x,j] == edges[x^(1<<j),j] for x,j in edges)
    pos = sum(s==1 and not (x>>j & 1) for (x,j),s in edges.items())
    assert pos == expected
    squares=0
    for j,k in combinations(range(9),2):
        for x in range(512):
            if x & ((1<<j)|(1<<k)):
                continue
            sq = [edges[x,j],edges[x,k],edges[x^(1<<k),j],edges[x^(1<<j),k]]
            assert sq != [1,1,1,1] and signed(sq.count(-1)) == (1 if k==8 else -1)
            squares += 1
    assert squares == 4608
    full = {t for t in range(256) if all(edges[x^t,j]==s for (x,j),s in edges.items())}
    assert full == h
    print('full periods, positive edges, squares:', sorted(full), pos, squares)
