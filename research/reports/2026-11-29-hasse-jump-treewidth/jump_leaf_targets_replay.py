"""Compare every outgoing target on a fork with a direct leaf test.

The fork has two different incoming intersections and a third outgoing
one. One procedure sees the three separate bags. The independent leaf
reader sees only the union graph and the prescribed target. Compress a
layer of target assignments only when both its entire leaf row set and
its set of matching output subtrees agree. Keep the multiplicities.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import prod

from jump_leaf_adhesion_replay import graph
from jump_leaf_catalogue_replay import shapes
from jump_leaf_dual_replay import possibilities, solver, vertices
from jump_leaf_segment_replay import tables
from jump_width_bulk_replay import words
from jump_width_loads_replay import below


def assignments(q, cap):
    """Product count before any merging or graph tests."""
    if q is None:
        return 1
    room = cap - q[0].bit_count()
    if room < 0:
        return 0
    if len(q) == 1:
        return room + 1
    return len(words(room)) * prod(assignments(child, cap) for child in q[1:])


def compare(guide, boundary, edges, cap, visit):
    whole = vertices(guide)
    out = visit(guide, edges, cap, boundary)
    tip, segment = tables(graph(whole, edges), boundary, cap)
    positions = defaultdict(set)

    def register(p):
        mask, _, kids = p
        sons = tuple(map(register, kids))
        q = (mask, *sons, None) if len(sons) == 1 else (mask, *sons)
        positions[q].add(p)
        return q

    for p in out:
        q = register(p)
        assert q in shapes(boundary)

    @cache
    def layer(q):
        if q is None:
            return {(tip(0, 0), frozenset()): 1}
        mask = q[0]
        room = cap - mask.bit_count()
        result = Counter()
        if room < 0:
            return result
        if len(q) == 1:
            for i in range(room+1):
                match = frozenset(p for p in positions[q] if below(p[1], (i,)))
                result[tip(mask, i), match] += 1
            return result
        for (left, ls), a in layer(q[1]).items():
            for (right, rs), b in layer(q[2]).items():
                eligible = [p for p in positions[q] if p[2][0] in ls
                            and (q[2] is None or p[2][1] in rs)]
                for word in words(room):
                    rows = segment(mask, word, left, right)
                    match = frozenset(p for p in eligible if below(p[1], word))
                    result[rows, match] += a*b
        return result

    stats = Counter(graphs=1)
    for q in shapes(boundary):
        assert sum(layer(q).values()) == assignments(q, cap)
        for (rows, match), count in layer(q).items():
            actual = any(p in out for p in match)
            expect = any(seen == whole for _, seen in rows)
            assert actual == expect, (guide, boundary, edges, cap, q, rows, match)
            stats['target classes'] += 1
            stats['targets'] += count
            if actual:
                stats['accepted'] += count
    assert bool(stats['accepted']) == bool(out)
    return stats


def main():
    guide, boundary = (7, (11,), (22,)), 5
    choices = sorted(possibilities(guide))
    assert len(choices) == 7
    visit = solver(Counter())
    for cap in (1, 2, 3):
        stats = Counter()
        for size in range(len(choices)+1):
            for es in combinations(choices, size):
                stats.update(compare(guide, boundary, frozenset(es), cap, visit))
        assert stats['graphs'] == 128 and 0 < stats['accepted'] < stats['targets']
        print('capacity', cap, dict(sorted(stats.items())), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
