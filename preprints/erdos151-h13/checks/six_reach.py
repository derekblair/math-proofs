"""Check the two remaining (5,21,39) cases using distances and pair labels."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from six_pairs import FULL, V, bits, graphs, vertices

# Positions 0 through 5 are doubles, 6 and 7 the two triples.
SUPPORT = range(8)
PAIRS = [x for x in range(64) if bits(x) == 2]
FLOOR = {5: 93, 6: 83, 7: 74}


def layouts():
    family = graphs()
    # The intersection size and two side sizes determine an ordered
    # pair of subsets up to permutation. Keep all labeled double graphs.
    for a, b in product(range(7), repeat=2):
        for c in range(max(0, a+b-6), min(a, b)+1):
            left = (1 << a)-1
            right = ((1 << b)-1) << (a-c)
            for edge, i, j in product(range(2), repeat=3):
                if edge and (c or a+b > 4):
                    continue
                if a+edge > 5+i or b+edge > 5+j or c > i+j:
                    continue
                for m, group in family.items():
                    reduced = 4*(a+b+2*edge)+m-4*(i+j)
                    if reduced < 32 or (edge and a+b == 4 and reduced < 36):
                        continue
                    for adj in group:
                        if any(row & s and s >> u & 1 for u, row in enumerate(adj)
                               for s in (left, right)):
                            continue
                        rows = tuple(row | 64*(left >> u & 1) | 128*(right >> u & 1)
                                     for u, row in enumerate(adj)) + (left | 128*edge, right | 64*edge)
                        if any(bits(rows[u] & rows[6]) > 2+i or
                               bits(rows[u] & rows[7]) > 2+j for u in V):
                            continue
                        yield rows, i, j, reduced, m, edge


@cache
def degrees(e, i, j):
    return [d+(5+i, 5+j) for d in product(range(5, 8), repeat=6)
            if 26*8+sum(d)+10+i+j == 2*e]


def passing_degrees(e, rows, i, j, count):
    neighbors = [[v for v in SUPPORT if r >> v & 1] for r in rows]
    pairs = [(u, v, bits(rows[u] & rows[v])) for u, v in combinations(SUPPORT, 2)]
    # All vertices off the support have degree eight, so none can
    # be distant. Two-step paths through them can only reduce far.
    far = [sum(u != v and v not in neighbors[u] and not rows[u] & rows[v]
               for v in SUPPORT) for u in SUPPORT]
    for d in degrees(e, i, j):
        count['tested'] += 1
        if any(len(neighbors[u]) > d[u] for u in SUPPORT):
            continue
        if any(n > d[u]+d[v]-10 for u, v, n in pairs):
            continue
        count['common'] += 1
        sums = [8*d[u]-sum(8-d[v] for v in neighbors[u]) for u in SUPPORT]
        if any(sums[u]+FLOOR[d[u]] > e for u in SUPPORT):
            continue
        count['cuts'] += 1
        fives = [u for u in SUPPORT if d[u] == 5]
        # At most 5*4 private vertices in the 28-vertex cut. When
        # far = 2, all five groups need four private vertices each.
        if any(61 > sums[u]+20+2*far[u] for u in fives):
            continue
        count['distance'] += 1
        assert all(far[u] >= 2 and (far[u] > 2 or sums[u] == 37) for u in fives)
        if any(1+4+sum(v != u and bits(rows[u] & rows[v]) >= 2 for v in neighbors[t]) > d[t]
               for u in fives if far[u] == 2 for t in neighbors[u]):
            continue
        count['full'] += 1
        yield d


def labeled(rows, reduced, m, edge):
    # Fix the first triple and try every possible intersection size.
    # Test the actual disjointness constraints at each edge, allowing
    # a repeated label except when the bill is at most 34. Three
    # copies and at least five private vertices exceed ten slots.
    left, right = rows[6] & FULL, rows[7] & FULL
    for y in (56,) if edge else (56, 49, 35, 7):
        x = 7
        choices = []
        for r in rows[:6]:
            blocked = (x if r & 64 else 0) | (y if r & 128 else 0)
            choices.append([v for v in PAIRS if not v & blocked])
        order = sorted(V, key=lambda u: (len(choices[u]), -bits(rows[u])))
        labels = [0]*6

        def extend(t):
            if t < 6:
                u = order[t]
                for v in choices[u]:
                    if labels.count(v) >= (1 if reduced == 32 else 2):
                        continue
                    if any(labels[z] & v for z in vertices(rows[u])):
                        continue
                    labels[u] = v
                    if extend(t+1):
                        return True
                    labels[u] = 0
                return False
            k, l = (sum(v & s == v for v in labels) for s in (x, y))
            if reduced == 32:
                if bits(left & right) >= 2:
                    assert x == y and bits(left | right) <= 3
                if m >= 16:
                    for side, n in ((left, k), (right, l)):
                        if bits(side) == 3:
                            assert n == 3
                        if edge and bits(side) >= 2:
                            assert n >= 2
            if m == 18 and left | right == FULL:
                assert not x & y and k+l == 6
            # Each triple has at least nine private vertices on its
            # marks. Complementary triples together have exactly 21.
            def room(g, pairs):
                return g+2*pairs <= 15 and (reduced > 34 or g+pairs <= 12)

            return any(room(g, k) and room(h, l) and (x & y or g+h == 21)
                       for g, h in product(range(9, 13), repeat=2))

        if extend(0):
            return True
    return False


def check():
    counts = {e: Counter() for e in (129, 130)}
    total = separate = fits = 0
    for rows, i, j, reduced, m, edge in layouts():
        total += 1
        # Also test the separated cases with a six before using the
        # degree or distance filters, including all cubic covers.
        possible = None
        if not edge and i+j:
            separate += 1
            possible = labeled(rows, reduced, m, edge)
            fits += possible
        for e, count in counts.items():
            for d in passing_degrees(e, rows, i, j, count):
                if not edge and not i+j:
                    assert rows[6] | rows[7] == FULL and not rows[6] & rows[7]
                    for side in rows[6:]:
                        assert sorted(bits(rows[z] & FULL) for z in vertices(side)) == [0, 2, 2]
                if possible is None:
                    possible = labeled(rows, reduced, m, edge)
                assert not possible, (e, rows, d)
    print('layouts', total, 'separated with a six', separate, 'label fits before degrees', fits)
    assert (total, separate, fits) == (3744, 230, 4)
    expected = {129: [91538, 19982, 14128, 4, 4], 130: [6084, 4635, 4196, 252, 104]}
    for e, count in counts.items():
        stages = ['tested', 'common', 'cuts', 'distance', 'full']
        assert [count[k] for k in stages] == expected[e]
        print(e, dict(count), 'survivors', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
