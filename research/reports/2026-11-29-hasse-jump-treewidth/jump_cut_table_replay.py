"""Compare the raw list machine with unpruned trees at every depth.

The machine projects ternary assignments, preserving multiplicities.
The oracle looks at each tree once and records its three independent
requirements (rounds, single budget and sibling budget).
"""

from collections import Counter
from functools import cache
from itertools import permutations, product

from jump_cut_palette_replay import covers, orders, partition, rename, siblings, target, trees


@cache
def bank(n):
    if not n:
        return ((),)
    tails = tuple(tuple(i+1 for i in a) for a in bank(n-1))
    return tuple((0,) + s for s in tails) + tails + tails


@cache
def shapes(s):
    out = []
    for tree in trees(len(s)):
        def lift(node):
            return tuple(s[i] for i in sorted(node))

        depth = max((sum(i in node for node in tree) for i in range(len(s))), default=1)
        out.append((depth, tuple(map(lift, tree)),
                    tuple((lift(a), lift(b)) for a, b in siblings(tree))))
    return out


def compare(n, edges, stats):
    full = tuple(range(n))
    xs = bank(n)
    assert len(xs) == 3**n and len(set(xs)) == 2**n

    @cache
    def count(s):
        def row(x):
            return (tuple(i for i in full if i not in s and (x, i) in edges),
                    tuple(i for i in full if i not in s and (i, x) in edges))
        return len(set(map(row, s)))

    # The oracle checks ordered pairs against exterior vertices directly.
    def load(s):
        return len({frozenset((i, d) for i in full if i not in s
                              for d, e in enumerate(((x, i), (i, x))) if e in edges)
                    for x in s})

    supports = set(xs)
    values = {s: load(s) for s in supports}
    assert all(values[s] == count(s) for s in supports)
    req = {s: {(t, max(values[a] for a in nodes),
                max((values[a]+values[b] for a, b in pairs), default=0))
               for t, nodes, pairs in shapes(s)} for s in supports}

    @cache
    def test(k, b):
        old = ()

        def bit(s, w):
            a = tuple(i for i in s if i in w)
            r = tuple(i for i in s if i not in w)
            return (a and r and a in old and r in old and count(a)+count(r) <= b)

        for t in range(1, n+2):
            old = tuple(s for s in xs if count(s) <= k and
                        (len(s) <= 1 or any(bit(s, w) for w in old)))
            good = {s for s in supports if any(i <= t and j <= k and h <= b
                                                for i, j, h in req[s])}
            assert set(old) == good
            assert len(old) == sum(2**(n-len(s)) for s in good)
            stats['rounds'] += 1
            stats['cells'] += len(supports)
            stats['records'] += len(old)
        return full in old

    for k, b in product(range(n+1), repeat=2):
        test(k, b)
    low = next((i for i in range(n) if test(i, i+i)), n)
    high = next((i for i in range(n) if test(i, i)), n)
    _, single, _, paired, _, _ = partition(n, edges)
    assert (low, max(1, high)) == (single, paired)
    stats['readings'] += 1
    stats['trials'] += test.cache_info().currsize


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(5):
        for order in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            for mode in (False, True):
                compare(n, target(covers(n, order), mode), stats)
    assert stats['readings'] == 486
    print('list machine', dict(sorted(stats.items())))
