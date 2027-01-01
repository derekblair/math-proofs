"""Check the missed double at 127 edges and the two census differences."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blank_partitions import previous
from count_triples import triples
from rounded import after_floor39
from triple_partitions import external_pass


MARKS = frozenset(range(6))
SIDES = tuple(map(frozenset, combinations(MARKS, 3)))
X = frozenset((0, 1))


def layouts():
    # Fix the missed double X. Try both orientations of the larger block
    # and all multiset choices of the three other doubles, which meet X.
    pairs = tuple(map(frozenset, combinations(MARKS-X, 2)))
    for k, j in product(SIDES, repeat=2):
        if len(X & k) != 1 or len(X & j) != 1 or j in (k, MARKS-k):
            continue
        for ds in combinations_with_replacement(pairs, 3):
            if not all(d <= k for d in ds):
                continue
            assert set(ds) == {k-X}
            for m in range(1, 4):
                yield ds, k, j, m


def row_bounds():
    # Maximize each private group with all other sizes relaxed. Every
    # restricted row including that group must satisfy the mark bound.
    domains = [frozenset(s) for n in range(1, 7) for s in combinations(MARKS, n)]
    tried = together = split = 0
    capacities = Counter()
    for ds, k, j, m in layouts():
        tried += 1
        r, s = sorted(ds[0])
        large = (j,)*m + (MARKS-j,)*(4-m)
        labels = (X, k, MARKS-k, MARKS-k) + ds + large
        sizes = {a: min([4] + [3+len(w)-sum(a in z and z <= w for z in labels)
                               for w in domains if a in w]) for a in MARKS}
        rows = {a: {i for i, z in enumerate(labels) if a in z} for a in (r, s)}
        left, right = (len(rows[a])+sizes[a] for a in (r, s))
        union = len(rows[r] | rows[s])+sizes[r]+sizes[s]
        assert len(rows[r] & rows[s]) >= 4 and min(left, right) <= 7
        if (r in j) == (s in j):
            assert max(left, right) <= 7 and union < 10
            together += 1
            continue
        split += 1
        assert all(z & d for z in large for d in ds+(X,))
        # Every vertex needs two neighbors on the other side.
        if min(m, 4-m) < 2:
            continue
        assert len(rows[r] & rows[s]) == 4 and union <= 11
        capacities[tuple(sorted(sizes.values()))] += 1
    assert (tried, together, split) == (360, 72, 288)
    assert capacities == {(1, 2, 3, 3, 4, 4): 96}
    print('oriented layouts, same side, split, possible private ceilings',
          tried, together, split, dict(capacities))


def edges():
    # Four common entries are isolated. Start with all bipartite graphs
    # on the exclusive entries. The first two on each side are triples.
    results = Counter()
    for l, r in product(range(2, 4), range(2, 5)):
        if not 6 <= l+r <= 7:
            continue
        positions = list(product(range(l), range(r)))
        for bits in range(1 << len(positions)):
            if bits & 3 != 3 or (bits >> r) & 3 != 3:
                continue
            left = [(bits >> (i*r)) & ((1 << r)-1) for i in range(l)]
            right = [sum(((v >> i) & 1) << k for k, v in enumerate(left)) for i in range(r)]
            if any((v[0] & v[1]).bit_count() > 2 for v in (left, right)):
                continue
            u = 4+l+r
            m = bits.bit_count()
            assert m <= 9 and m+2 <= u
            results[u, m] += 1
    # Use the unrounded floors at the actual restored orders.
    live = set()
    for s in range(39, 47):
        t, p = 52-s, s-29
        assert t+p == 23 and 254+s+t == 306
        for u, m in results:
            if 127+s-9*u+m >= {28: 93, 27: 83}[38-u]:
                live.add((t, p, s, u, m))
    assert live == {(6, 17, 46, 11, 9)}
    print('exclusive graphs by union size and edges', sorted(results.items()))
    print('restoration survivors (t,p,s,union,edges)', sorted(live))


def stayed(e, t, p, s):
    if not previous(e, t, p, s) or (t == 8 and p > 15) or (t == 7 and p > 18):
        return False
    total = s+2*t+p
    if e == 126 and total > 74 or e <= 128 and (t, p, s) == (4, 24, 39):
        return False
    if (e, s) in ((126, 41), (127, 40)) and 2*t+p > 32:
        return False
    if total == 75:
        if e == 127 and t+p <= 23 and s > 46:
            return False
        if e >= 128 and t+p <= 25 and p > 22:
            return False
    return True


def current(e):
    for t, p, s in after_floor39(e):
        total = s+2*t+p
        if e <= 128 and total > (74 if e == 126 else 75):
            continue
        if e == 126 and (s < 40 or (s == 40 and total > 71)):
            continue
        if s == 39 and (t >= 6 or (e <= 128 and
                ((t == 4 and p > 23) or (t == 5 and p not in (20, 21))))):
            continue
        if (t == 8 and p > 15) or (t == 7 and p > 18):
            continue
        if (e, s) in ((126, 41), (127, 40)) and 2*t+p > 32:
            continue
        if total == 75:
            if e == 127 and t+p <= 23 and (t, p, s) != (6, 17, 46):
                continue
            if e >= 128 and t+p <= 25 and p > 22:
                continue
        yield t, p, s


def census():
    before, after, external = [], [], []
    for e in range(126, 131):
        old = {r for r in triples(e) if stayed(e, *r)}
        new = set(current(e))
        removed = {(7, 16, 45), (8, 15, 44)} if e == 127 else set()
        assert removed <= old and old-removed == new and all(map(external_pass, removed))
        if e == 127:
            assert {r for r in new if sum(r)+r[0] == 75 and sum(r[:2]) <= 23} == {(6, 17, 46)}
        before.append(len(old))
        after.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(removed))
    assert before == [410, 397, 313, 204, 96] and sum(before) == 1420
    assert after == [410, 395, 313, 204, 96] and sum(after) == 1418
    assert external == [408, 393, 311, 203, 96] and sum(external) == 1411
    print('source', after, sum(after), 'with external exclusions', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    row_bounds()
    edges()
    census()
