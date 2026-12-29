"""Recover the canonical triple using only constrained rank values.

Every ordinary column-prefix request uses the cover graph of a
height-two order with the original vertex names. Only the harness
reads a returned side or a basis from the independent routine.
"""
from collections import Counter
from itertools import combinations
from random import Random

from jump_probe_certificate_replay import dimension, valid, vertices
from jump_terminal_cut_replay import certified_cut, minimum_cut


def reconstruct(rows, left, right, stats):
    full = (1 << len(rows))-1

    def value(graph, a, b):
        stats['values'] += 1
        # Independently ask whether a side at each budget exists.
        # This check enumerates the free vertices of the request.
        free = full ^ (a | b)
        extra = free
        ranks = set()
        while True:
            candidate = a | extra
            ranks.add(dimension(graph[i] & ~candidate for i in vertices(candidate)))
            if extra == 0:
                break
            extra = (extra-1) & free
        yes = [any(r <= j for r in ranks) for j in range(len(graph))]
        count = yes.count(False)
        assert count == minimum_cut(graph, a, b)[1]
        stats['budget tests'] += len(yes)
        stats['rejections'] += count
        stats['zero ranks'] += count == 0
        return count

    optimum = value(rows, left, right)
    side = left
    for i in vertices(full ^ left):
        if value(rows, left, right | (1 << i)) > optimum:
            side |= 1 << i
    stats['recovered names'] += (side ^ left).bit_count()

    def prefix(a, m):
        live = (full ^ a) & ((1 << m)-1)
        upper = [r & live if a >> i & 1 else 0 for i, r in enumerate(rows)]
        graph = upper.copy()
        for i, r in enumerate(upper):
            for j in vertices(r):
                assert upper[j] == 0 and i != j
                graph[j] |= 1 << i
        stats['masked orders'] += 1
        return value(graph, a, full ^ a)

    def tests(a):
        mask = 0
        for i in vertices(full ^ a):
            if prefix(a, i) < prefix(a, i+1):
                mask |= 1 << i
        assert mask.bit_count() == optimum
        return mask

    return side, tests(side), tests(full ^ side)


def check(rows, left, right, stats):
    answer = reconstruct(rows, left, right, stats)
    expected = certified_cut(rows, left, right)
    assert valid(rows, left, right, expected)
    assert answer == expected[:3]
    stats['triples'] += 1


def graph(n, edges):
    rows = [0]*n
    for x, y in edges:
        rows[x] |= 1 << y
        rows[y] |= 1 << x
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            rows = graph(n, (edges[i] for i in vertices(mask)))
            for a in range(1 << n):
                for b in range(1 << n):
                    if not a & b:
                        check(rows, a, b, stats)
            stats['graphs'] += 1
    print('all simple graphs through four vertices', dict(sorted(stats.items())))
    stats = Counter()
    rng = Random(196804)
    for n in range(5, 13):
        for _ in range(8):
            rows = graph(n, (e for e in combinations(range(n), 2) if rng.getrandbits(1)))
            for _ in range(48):
                a = rng.getrandbits(n)
                check(rows, a, rng.getrandbits(n) & ~a, stats)
            stats['graphs'] += 1
    print('seeded graphs through twelve vertices', dict(sorted(stats.items())))
