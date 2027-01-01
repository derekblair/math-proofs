"""Five blanks at 128 edges and the combined limits at forty incidences."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seven_prices import current as before
from local_prices import gain
from triple_partitions import external_pass


def degrees():
    # Sum the pointwise bounds in the two cases. The total deficit in Q
    # is sixteen. The six positive vertices spend at most fourteen of it.
    table = [(i, d) for d in range(5, 9) for i in range(10-d)]
    for i, d in table:
        beta = max(0, i-2) + 2*(i == 4)
        paid = gain(i, d) + 2*(d == 5)
        assert 2*beta <= paid
        if i <= 2:
            assert 2*beta + 3*(8-d) <= paid + 7*(i == 2)
    assert len(table) == 14
    labels = [a for a in combinations_with_replacement(range(2, 5), 6)
              if sum(a) == 40-23]
    checked = 0
    for a in labels:
        q = a.count(4)
        assert a.count(3) + 2*q == 5
        for ds in product(*(range(5, 10-i) for i in a)):
            if ds.count(5) > 2:
                continue
            outside = 16-sum(8-d for d in ds)
            if outside < 0:
                continue
            checked += 1
            lower = sum(gain(i, d) for i, d in zip(a, ds)) + 3*outside
            assert lower >= 12+4*q
            if q:
                # A four-mark vertex sees at most one double and no
                # larger label. Even a double of degree five pays the
                # price of its deficit with the seven-unit allowance.
                assert 2*(5+2*q) + 3*(93+5*8-128) - 7 - 2*2 >= 18
                assert 23 + 2*2 > 4*4 + 10
                assert ((40+5-34-3)**2+12)//2 == 38 < 4+2*18
    print('vertex types', len(table), 'label profiles', len(labels), 'degree lists', checked)


def matching():
    # The five triples occupy vertices 0 to 4. Vertex 5 is the double.
    edges = list(combinations(range(6), 2))
    rows = list(combinations(range(6), 4))
    totals = [0, 0, 0]
    for mask in range(1 << len(edges)):
        adj = [0]*6
        for k, (x, y) in enumerate(edges):
            if mask >> k & 1:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
        if any(adj[x] >> y & 1 and adj[x] & adj[y] for x, y in edges):
            continue
        deg = [(v & 31).bit_count() for v in adj[:5]]
        if any(y < 5 and adj[x] >> y & 1 and deg[x]+deg[y] > 3 for x, y in edges):
            continue
        totals[0] += 1
        mass, hits = sum(deg), adj[5].bit_count()
        weight = sum((2 if x < 5 else 1)*(2 if y < 5 else 1)*2
                     for x, y in edges if adj[x] >> y & 1)
        assert weight == 4*(mass+hits) <= 36
        # A nonmatching edge costs at least three blank contacts to
        # triples, giving R >= 6 and weight >= 40.
        if max(deg) > 1:
            assert weight < 4 + 2*(12+6)
            continue
        totals[1] += 1
        assert mass <= 4 and 2*hits+mass <= 10 and weight <= 28
        if weight >= 28:
            totals[2] += 1
            assert (mass, hits) == (4, 3)
            assert all(any(adj[x] >> y & 1 for x, y in combinations(row, 2)) for row in rows)
            assert 3+4 <= 7
            assert weight < 1040+18*5+2*12-28*40-4
    assert all(totals)
    print('graphs', 1 << len(edges), 'degree test, matching, equality', totals)


def current(e):
    for t, p, s in before(e):
        if e == 128 and s == 40 and t == 5 and p > 22:
            continue
        yield t, p, s


def census():
    from local_prices import current as tranche71
    removed = {126: {(6, 19, 40), (7, 14, 40)}, 128: {(5, 23, 40)}}
    source, external = [], []
    for e in range(126, 131):
        old, new = set(tranche71(e)), set(current(e))
        assert new <= old and old-new == removed.get(e, set())
        assert all(external_pass(v) for v in old-new)
        if e == 126:
            assert all(t <= 6 and (t < 6 or p <= 18) for t, p, s in new if s == 40)
            assert (6, 18, 40) in new
        if e == 128:
            assert (5, 22, 40) in new
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
        print(e, 'removed', sorted(old-new), 'still external', sorted(v for v in new if not external_pass(v)))
    assert source == [401, 392, 309, 201, 94] and sum(source) == 1397
    assert external == [400, 390, 307, 200, 94] and sum(external) == 1391
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    degrees()
    matching()
    census()
