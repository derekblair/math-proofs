"""Use the numerical exchange table for every scalar call in discovery.

The cached quantities here are mathematical function values. The replay
counts requests separately from evaluations and makes no timing claim.
The independent certificate routine is only a check on the returned triple.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations

from jump_cut_palette_replay import covers, orders, partition, rename, target
from jump_probe_certificate_replay import valid, vertices
from jump_probe_discovery_replay import _read, discover
from jump_probe_table_replay import graph, value
from jump_terminal_cut_replay import certified_cut


def machine(stats):
    @lru_cache(maxsize=32768)
    def minimum(rows, terminals, left):
        return value(rows, vertices(terminals), vertices(left), stats)

    @lru_cache(maxsize=8192)
    def service(rows, terminals, left):
        full = (1 << len(rows)) - 1
        rank = minimum(rows, terminals, left)
        side = left
        for x in vertices(full ^ left):
            if minimum(rows, terminals | (1 << x), left) > rank:
                side |= 1 << x
        stats['forced vertices'] += (side ^ left).bit_count()

        def prefix(a, j):
            # The new order has only arcs from a into the first j columns
            # of its complement. Every arc is a cover.
            live = ((1 << j) - 1) & ~a
            edges = ((x, y) for x in vertices(a) for y in vertices(rows[x] & live))
            masked = tuple(graph(len(rows), edges))
            stats['masked ranks'] += 1
            return minimum(masked, full, a)

        def basis(a):
            return sum(1 << x for x in vertices(full ^ a)
                       if prefix(a, x) < prefix(a, x + 1))

        result = side, basis(side), basis(full ^ side)
        certificate = certified_cut(rows, left, terminals ^ left)
        assert valid(rows, left, terminals ^ left, certificate)
        assert result == certificate[:3] and rank == result[1].bit_count()
        stats['certified triples'] += 1
        return result

    def walk(rows):
        n = len(rows)
        full = (1 << n) - 1
        jobs, leaves, forks = [(full, 0)], [], {}
        for _ in range(2*n + 1):
            region, t = jobs.pop(0) if jobs else (0, 0)
            masks = [0]
            for x in vertices(t):
                masks += [w | (1 << x) for w in masks]
            # Request even the rejected masks and preserve the first tie.
            replies = [service(rows, t, w) for w in masks]
            stats['requests'] += len(replies)
            good = [(a, u, v) for a, u, v in replies
                    if 3*max((t & a).bit_count(), (t & ~a).bit_count()) <= 2*t.bit_count()]
            if region.bit_count() < 2:
                leaves.extend(vertices(region))
                continue
            if t.bit_count() >= 2:
                price = lambda r: max(r[1].bit_count(), r[2].bit_count())
                a, u, v = min(good, key=price)
                stats['ties'] += sum(price(r) == price((a, u, v)) for r in good) > 1
                inside, outside = region & a, region & ~a
                near, far = (t & a) | u, (t & ~a) | v
                if inside and outside:
                    forks[region] = inside, outside
                    jobs[:0] = [(inside, near), (outside, far)]
                    stats['splits'] += 1
                    continue
                t = near if inside else far
                stats['refreshes'] += 1
            first = region & -region
            forks[region] = first, region ^ first
            jobs[:0] = [(first, 0), (region ^ first, t | first)]
        assert not jobs and (leaves, forks) == discover(rows)
        return leaves, forks

    return walk


def check(walk, n, arcs, stats):
    rows = tuple(graph(n, arcs))
    leaves, forks = walk(rows)
    k = partition(n, target(arcs, False))[1]
    _read(n, arcs, leaves, forks, k, stats)
    stats['permutations'] += 1
    stats['changed orders'] += leaves != list(range(n))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    walk = machine(totals)
    for n in range(6):
        for rel in sorted({rename(r, p) for r in orders(n) for p in permutations(range(n))}):
            check(walk, n, covers(n, rel), totals)
    assert totals['permutations'] == 4474 and totals['tapes'] == 8948
    assert all(totals[k] for k in ('changed orders', 'ties', 'refreshes', 'splits', 'forced vertices'))
    print('all labelled orders through five vertices', dict(sorted(totals.items())))

    totals = Counter()
    walk = machine(totals)
    for n in range(6, 10):
        path = {(i, j) for i in range(0, n, 2) for j in (i-1, i+1) if 0 <= j < n}
        for arcs in (path, {(n-1-i, n-1-j) for i, j in path},
                     {(i, i+n//2) for i in range(n//2)}):
            check(walk, n, arcs, totals)
    assert totals['longest exchange'] >= 1
    print('height-two paths and separated pairs', dict(sorted(totals.items())))
