"""Independently replay the nine-node chart using signed suffix powers."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

LIMIT = (16, 8, 4)
WORD = "02020210212020120102120120201021"

def pack(c):
    return tuple(sorted((i, v) for i, v in c.items() if v))

def positions(origin, word, modulus=None):
    e = origin
    y_steps = []
    yield 0, e, 0, ()
    for i, edge in enumerate(word):
        assert edge in (0, 1, 2)
        sign = (-1)**i
        if edge == 1:
            e += sign
        if edge == 2:
            y_steps.append((e, sign))
        power = 0
        lamps = Counter()
        for level, sense in reversed(y_steps):
            j = power if sense > 0 else power - 1
            if level != 0:
                lamps[level, j if modulus is None else j % modulus] += sense
            power += sense
        yield (i + 1) % 2, e, power, pack(lamps)

def profile(e, word, width, modulus=None):
    assert len(word) in (16,32) and all(x != y for x,y in zip(word, word[1:]+word[:1]))
    path = list(positions(e, word, modulus))
    assert path[-1][:3] == path[0][:3]
    assert all(0 <= s[1] <= width for s in path)
    mixed = Counter()
    dedup = {1: set(), 2: set(), 3: set()}
    equal = set()
    for a,b in combinations(path[:-1], 2):
        if a[:2] != b[:2]:
            continue
        if a[2] != b[2]:
            lo, hi = sorted((a,b),key=lambda t:t[2])
            r = hi[2]-lo[2]
            assert r in dedup
            mixed[r] += 1
            rhs = Counter(dict(lo[3]))
            rhs.subtract(dict(hi[3]))
            t = lo[2]
            dedup[r].add(pack({(i,j-t if modulus is None else (j-t)%modulus):n
                               for (i,j),n in rhs.items()}))
            continue
        p = Counter(dict(a[3]))
        p.subtract(dict(b[3]))
        assert pack(p)
        if pack(p)[0][1] < 0:
            p = Counter({i:-v for i,v in p.items()})
        equal.add(pack(p))
    assert set(mixed).issubset({1,2,3})
    return path[-1][3], sorted(equal), tuple(len(dedup[i]) for i in (1,2,3)), tuple(mixed[i] for i in (1,2,3))

endpoint, eq, mixed, raw = profile(0, list(map(int, WORD)), 1)
assert endpoint == () and mixed == LIMIT and raw == (60,32,8)
normalized = set()
for relation in eq:
    assert all(level == 1 for (level,j), val in relation)
    offset = min(j for (level,j), val in relation)
    normalized.add(tuple((j-offset,val) for (level,j),val in relation))
assert normalized == {((0, 1),), ((0, 1), (2, -1)), ((0, 1), (2, 1))}

BASIS = tuple((e,j) for e in (1,2) for j in range(4))
def dense(row):
    d = dict(row)
    assert set(d).issubset(BASIS)
    return [d.get(x,0) for x in BASIS]

def lattice(H, row):
    cols = [H[:,i] for i in range(H.cols)] if H is not None else []
    for t in range(4):
        cols.append(Matrix(dense([((e,(j+t)%4),c) for (e,j),c in row])))
    return hermite_normal_form(Matrix.hstack(*cols))

def is_in(H, row):
    if not row:
        return True
    if H is None:
        return False
    return hermite_normal_form(Matrix.hstack(H, Matrix(dense(row)))) == H

chart = json.loads(Path(__file__).with_name("resonance-chart.json").read_text())
visited = {}
mixed_sets = set()
def visit(i,H):
    assert 0 <= i < len(chart)
    if i in visited:
        assert visited[i] == H
        return
    visited[i] = H
    e, w, links = chart[i]
    endpoint, equal, mixed, _ = profile(e,w,2,4)
    assert is_in(H,endpoint)
    assert len(equal) == len(links) and all(x<=y for x,y in zip(mixed,LIMIT))
    mixed_sets.add(mixed)
    for row, j in zip(equal,links):
        assert not is_in(H,row)
        K = lattice(H,row)
        assert K != H
        visit(j,K)

visit(0, None)
assert len(chart) == len(visited) == 9
assert mixed_sets == {(12,6,0), (6,3,1), (3,2,2)}
print("PASS: two-level Laurent word, (16, 8, 4) distinct mixed equations, all nine resonant chart nodes.")
