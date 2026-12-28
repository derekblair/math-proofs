"""Five blanks, 23 private vertices and 41 incidences at 128 edges."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five127 import current as before, graphs
from low127 import gain
from triple_partitions import external_pass


def current(e):
    for t, p, s in before(e):
        if e <= 128 and t == 5 and s <= 41 and p > 22:
            continue
        yield t, p, s


def contacts(nbr, r):
    # Each nonsingleton triple component uses one partition. Combining
    # components in a block can only increase the required contacts.
    left = set(range(r))
    while left:
        component = {left.pop()}
        while more := left & set().union(*(nbr[x] for x in component)):
            component.update(more)
            left -= more
        yield max(0, 2*5+23+4*len(component)-42)


def check(q, family):
    r = 6-2*q
    labels = (3,)*r+(2, 4)*q
    profiles = [d for d in product(*(range(5, 10-i) for i in labels))
                if sum(8-k for k in d) <= 16]
    totals = Counter()
    for edges, nbr in family:
        if any(labels[x]+labels[y] > 6 for x, y in edges):
            continue
        cost = sum(contacts(nbr, r))
        if cost > 72-3*23:
            continue
        totals['graphs'] += 1
        n = [len(row & set(range(r))) for row in nbr]
        centers = sum(k >= 2 for k in n[:r])
        assert max(n[:r]) <= 2 and centers <= 1 and cost == 3*centers
        for d in profiles:
            # A quad, or a five off the center with no quad, spends
            # all spare at itself and in its open neighborhood.
            x = 5 if q else next((v for v in range(r) if d[v] == 5 and n[v] <= 1), None)
            if x is not None:
                budget = 16-2*r
                need = 8*5-(128-93)-2*n[x]
                assert d[x] == 5 and (8-d[x]-2*(x < r))+need >= budget
                # A distant vertex has degree at most seven and neither
                # it nor its neighbors pay spare. It must be a center.
                far = (61-(128-93)-5*(9-5)+1)//2
                assert far == 3 and far > sum(2*k >= 3 for k in n[:r])
                totals['distance or spare'] += 1
                continue
            b = d.count(5)
            outside = 16-sum(8-k for k in d)
            g = sum(map(gain, labels, d))+3*outside
            w = 8*len(edges)
            assert b <= centers and g >= 24-5*b and w <= 24
            if 2*(g+2*cost) > w+24:
                totals['gain'] += 1
                continue
            # Each mark occurs once per matching edge. All rows are
            # short, so the restoration loses no edge at order 26.
            assert cost == 0 and g == 24 and n == [1]*6
            assert len(edges)+4 <= 7 and 2*g > w+22
            totals['restoration'] += 1
    print('quads', q, 'degree assignments per graph', len(profiles), dict(totals))
    return len(profiles), totals


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(5, 23, 41)} if e == 128 else set())
        assert all(map(external_pass, old-new))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [401, 387, 305, 199, 93] and sum(source) == 1385
    assert external == [400, 385, 303, 198, 93] and sum(external) == 1379
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    family = list(graphs())
    assert len(family) == 5789
    assert [q for q in range(4) if q*(264-256)+2*256+4*41+8*5+4*23 <= 816] == [0, 1]
    for i, d in product((0, 1), range(5, 9)):
        assert gain(i, d) >= 3*(8-d)
    assert check(0, family) == (57, {'graphs': 316, 'distance or spare': 17456,
                                   'gain': 541, 'restoration': 15})
    assert check(1, family) == (42, {'graphs': 470, 'distance or spare': 19740})
    sparse()
