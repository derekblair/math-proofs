"""Run a guide with three to six inputs without binarizing its centre.

Use each edge's own adhesion size as its price. On every success,
reconstruct the tree by first derivations and check every bag.
"""

from collections import Counter
from itertools import product

from jump_leaf_guide_replay import pairs, width
from jump_leaf_interior_replay import reconstruct, search


def edge_price(region, boundary, mask):
    return boundary.bit_count()


def sweep(centre, contacts, patterns):
    guide = (centre, *((a | 1 << (i+centre.bit_count()),) for i, a in enumerate(contacts)))
    n = centre.bit_count() + len(contacts)
    allowed = sorted(set().union(*(pairs(b[0]) for b in guide[1:])))
    stats = Counter()
    visit = search(edge_price, stats)
    for pattern in patterns:
        edges = frozenset(e for j, e in enumerate(allowed) if (pattern >> j) & 1)
        w = width(n, edges)
        for cap in (w, w+1):
            table = visit(guide, edges, cap)
            assert bool(table.roots) == (cap > w)
            if table.roots:
                reconstruct(table, guide, edge_price, cap, stats)
                stats['witnesses'] += 1
            stats['trials'] += 1
    assert stats['witnesses'] * 2 == stats['trials']
    print('centre', centre, 'contacts', contacts, dict(sorted(stats.items())))


def majority():
    tests = 0
    for n in range(1, 7):
        for p in product(range(4), repeat=n):
            for local, outside, slack in product(range(3), repeat=3):
                current = local + sum(p)
                size = current + outside
                # Give each child its least possible exterior count. Moving
                # more names outside it can only remove a majority.
                q = [sum(p)-v + outside for v in p]
                spends = sum(x > y for x, y in zip(p, q))
                assert spends <= int(current > outside)
                assert local + sum(p) + slack*spends <= current + slack*(current > outside)
                assert size >= current
                tests += 1
    print('simultaneous charges', tests)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    majority()
    sweep(1, (1,)*6, range(64))
    sweep(3, (1, 2, 3, 1), range(64))
    sweep(7, (3, 5, 6), (0, 7, 41, 170, 273, 365, 447, 511))
