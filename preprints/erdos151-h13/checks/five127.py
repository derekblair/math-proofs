"""Five blanks, 23 private vertices and 41 incidences at 127 edges."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from low127 import gain
from low_limits import current as before
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if e == 127 and t == 5 and s == 41 and p > 22:
            continue
        yield t, p, s


def inventories():
    labels = []
    for d, r, q in product(range(7), repeat=3):
        if d+r+q != 6 or 2*d+3*r+4*q != 41-23:
            continue
        if q*(264-254)+2*254+4*41+8*5+4*23 <= 816:
            labels.append((3,)*r + (2,)*d + (4,)*q)
    assert labels == [(3,)*6, (3,)*4+(2, 4)]
    return labels


def prices():
    for d in range(5, 9):
        for i in range(10-d):
            u = i >= 2
            a = gain(i, d)+2*(d == 5 and i >= 3)
            v = 2*max(i, 2)+4*(i == 4)
            assert 20+v <= a+3*d+6*u+3*(d == 5)
            assert 3*(d < 8)+v <= a+3*u+4


def degrees(labels, light):
    q, r = labels.count(4), labels.count(3)
    # All outside deficits can be assigned to private vertices at the
    # minimum price. Even eighteen distinct payers fit in 23 places.
    for pos in product(combinations_with_replacement((5, 6), r),
                       combinations_with_replacement((5, 6, 7), q)):
        inside = pos[0]+pos[1]+(5,)*q
        b = pos[0].count(5)+q
        for f, g in product(range(3), range(10)):
            h = 18-sum(8-d for d in inside)-3*f-2*g
            if h < 0:
                continue
            low, fives = 6+f+g+h, inside.count(5)+f
            if fives > 2 or (fives == 2 and low <= 10):
                continue
            # Each marked five needs six missing degrees. With at
            # most one triple neighbor, two must use disjoint shares
            # of the spare degrees outside the quads.
            if light and b == 2:
                spare = 18-2*r-3*q
                for i, j in product(range(2), repeat=2):
                    assert (6-2*i)+(6-2*j) > spare
                continue
            cost = sum(map(gain, labels, inside))+3*(3*f+2*g+h)
            assert cost+2*b >= 27+4*q
            yield cost


def graphs():
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        edges = [(x, y) for bit, (x, y) in enumerate(pairs) if mask >> bit & 1]
        nbr = [set() for _ in range(6)]
        for x, y in edges:
            nbr[x].add(y)
            nbr[y].add(x)
        if not any(nbr[x] & nbr[y] for x, y in edges):
            yield edges, nbr


def weights(labels, all_graphs, light):
    triples = {x for x, i in enumerate(labels) if i == 3}
    for edges, nbr in all_graphs:
        if any(labels[x]+labels[y] > 6 for x, y in edges):
            continue
        n = [len(row & triples) for row in nbr]
        if any(n[x]+n[y] > 3 for x, y in edges if x in triples and y in triples):
            continue
        if light and any(n[x] > 1 for x in triples):
            continue
        yield 2*sum((labels[x]-1)*(labels[y]-1) for x, y in edges)


def check():
    prices()
    all_graphs = list(graphs())
    assert len(all_graphs) == 5789
    print('triangle-free graphs', len(all_graphs))
    for labels, light in product(inventories(), (False, True)):
        q = labels.count(4)
        costs, values = list(degrees(labels, light)), list(weights(labels, all_graphs, light))
        R = 0 if light else 6
        floor = 2*(min(costs)+R)+4760-3722+18*5-28*41-4
        assert min(costs) >= 23+4*q+2*light
        assert max(values) <= 32+6*q-8*light < floor
        print('quads', q, 'light', light, 'degree profiles', len(costs),
              'minimum gain', min(costs), 'graphs', len(values),
              'maximum weight', max(values), 'required', floor)


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(5, 23, 41)} if e == 127 else set())
        assert all(map(external_pass, old-new))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [401, 387, 306, 199, 93] and sum(source) == 1386
    assert external == [400, 385, 304, 198, 93] and sum(external) == 1380
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check()
    sparse()
