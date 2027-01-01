"""Check the criticality restriction on the reverse controls of §1053.

This starts with copies in the envelope. It does not cover arbitrary
triangle-free graphs of independence number at most eight.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from root69_114 import BASE, canonical_order, critical, roots, valid, vertices


def edges(g, points=range(34)):
    return [(x, y) for x, y in combinations(points, 2) if g[x] >> y & 1]


def run(e):
    edits = [(i, j) for i, j in combinations(range(34), 2)
             if not BASE[i] >> j & 1 and not BASE[i] & BASE[j]]
    assert len(edits) == 13 and valid(BASE, 8, 129)
    reached = Counter()
    removable = Counter()
    hard = Counter()
    models = set()
    cuts = [set(), set()]
    for extra in combinations(edits, e - 129):
        if len({x for pair in extra for x in pair}) != 2 * len(extra):
            continue
        reached['matching'] += 1
        g = list(BASE)
        for x, y in extra:
            g[x] |= 1 << y
            g[y] |= 1 << x
        if any(e - sum(g[x].bit_count() for x in vertices(row)) < 69
               for row in g if row.bit_count() == 8):
            continue
        reached['floor'] += 1
        assert valid(g, 8, e)
        assert min(map(int.bit_count, g)) == 7
        assert tuple(critical(g)) == tuple(BASE)
        models.add(canonical_order(g)[0])
        h = 0
        for v in roots(g, e):
            assert sum(g[x].bit_count() == 7 for x in vertices(g[v])) == 133 - e
            left = [x for x in range(34) if v != x and not g[v] >> x & 1]
            assert len(left) == 25 and len(edges(g, left)) == 69
            key = canonical_order(tuple(sum((g[x] >> y & 1) << j for j, y in enumerate(left))
                                        for x in left))[0]
            count = 69 - len(edges(BASE, left))
            removable[count] += 1
            cuts[int(count == 0)].add(key)
            h += count == 0
        hard[h] += 1
        assert h < (4 if e == 132 else 12)
    print('edges, matchings, floor 69, graph types', e, reached['matching'], reached['floor'],
          len(models))
    print('removable internal edges to rooted cuts', sorted(removable.items()))
    print('critical cuts to matchings', sorted(hard.items()))
    print('noncritical / critical / shared cut types',
          len(cuts[0]), len(cuts[1]), len(cuts[0] & cuts[1]))
    assert reached['matching'] == (66 if e == 131 else 166)
    if e == 131:
        assert not reached['floor']
    else:
        assert reached['floor'] == 14 and len(models) == 6
        assert removable == {0: 12, 1: 42, 2: 84, 3: 28}
        assert hard == {0: 8, 2: 6}
        assert len(cuts[0]) == 19 and len(cuts[1]) == 1 and cuts[1] <= cuts[0]


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB roots115.py')
    run(131)
    run(132)
