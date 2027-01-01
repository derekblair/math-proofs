"""Check phase selection and bounded union recovery on binary supports.

The support of a leaf is a single bit, with zero reserved for an empty
operand. The reconstruction sees only the chosen masks and the number of
names. It has no access to the original tree, order or phase.
"""

from collections import Counter
from functools import cache
from math import comb

from jump_core_rank_replay import rank
from jump_probe_table_replay import graph


@cache
def trees(start, n):
    if n == 0:
        return (0,)
    if n == 1:
        return (1 << start,)
    return tuple((a, b) for k in range(1, n)
                 for a in trees(start, k) for b in trees(start+k, n-k))


def pad(t):
    if isinstance(t, int):
        return 0, (t, 0)
    a, b = t
    return ((pad(a), 0), (0, pad(b)))


def collect(t, depth, levels):
    if isinstance(t, int):
        return t
    a, b = t
    # Count the occupied operands independently of the recursive descent.
    proper = bool(support(a) and support(b))
    left = collect(a, depth+proper, levels)
    right = collect(b, depth+proper, levels)
    assert not left & right
    side = left | right
    if proper:
        assert side not in levels
        levels[side] = depth
    return side


@cache
def support(t):
    return t if isinstance(t, int) else support(t[0]) | support(t[1])


@cache
def rounds(n, marked, r):
    if not r:
        return frozenset({0, *(1 << i for i in range(n))}) | marked
    xs = rounds(n, marked, r-1)
    return xs | frozenset(a | b for a in xs for b in xs)


def shapes():
    stats = Counter()
    for n in range(9):
        all_trees = trees(0, n)
        assert len(all_trees) == (comb(2*n-2, n-1)//n if n else 1)
        rows = graph(n, [(i, i+1) for i in range(n-1)])
        ranks = [rank(rows, s) for s in range(1 << n)]
        for t in all_trees:
            levels, extra = {}, {}
            assert collect(t, 0, levels) == collect(pad(t), 0, extra) == (1 << n)-1
            assert extra == levels and len(levels) == max(0, n-1)
            stats['trees'] += 1
            peak = max((ranks[s] for s in levels), default=0)
            for r in range(4):
                parts = [frozenset(s for s, d in levels.items() if d % (r+1) == i)
                         for i in range(r+1)]
                assert sum(map(len, parts)) == len(levels)
                assert (r+1)*min(map(len, parts)) <= max(0, n-1)
                for marked in parts:
                    assert levels.keys() <= rounds(n, marked, r)
                    k = max([1, *(ranks[s] for s in marked)])
                    assert peak <= (1 << r)*k
                    stats['phases'] += 1
                    stats['empty selections'] += not marked
                    if r and not levels.keys() <= rounds(n, marked, r-1):
                        stats['last round needed'] += 1
    assert stats['last round needed']
    print('ordered trees', dict(sorted(stats.items())))


def perfect(start, count):
    if count == 1:
        return 1 << start
    half = count//2
    return perfect(start, half), perfect(start+half, half)


def tight():
    # With all first endpoints on the left, its rank is the matching size.
    # Phase zero selects the root and pairs of leaves, so the largest rank
    # in that phase is two. The upper factor 2^r is attained.
    for r in range(1, 8):
        pairs = 2 << r
        rows = graph(2*pairs, [(i, i+pairs) for i in range(pairs)])
        t = perfect(0, 2*pairs)
        levels = {}
        collect(t, 0, levels)
        selected = [s for s, d in levels.items() if d % (r+1) == 0]
        k = max(rank(rows, s) for s in selected)
        peak = max(rank(rows, s) for s in levels)
        assert k == 2 and peak == (1 << r)*k == pairs
        print('rounds', r, 'marked rank', k, 'peak rank', peak)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    shapes()
    tight()
