"""Check projection filters by presence in the routed source directory.

Run with python3 -B and assertions. Charge a path for the schedule header
and for every tested list entry, including misses. Test the entire schedule
even where an emitter might omit a projection.
"""
from collections import Counter
from itertools import permutations
from random import Random

from check_cut_panel_words import fetch, route
from check_cut_pivot import depth, rank


def check(raw, order, primes, p, stats):
    n, h = len(raw), depth(len(raw))
    rows = [sorted(set(row)) for row in raw]
    cols = [[x for x in range(n) if y in rows[x]] for y in range(n)]
    panels = route(raw, order, Counter())
    width = [1+len(rows[x])+len(cols[x]) for x in range(n)]
    paths = {}
    rational = 1
    for (s, t), directory in panels.items():
        for x in range(n):
            row = fetch(directory, x, h)
            assert (row is not None) == (x in s)
            if row is not None:
                assert row[0] == sorted(set(rows[x]).intersection(t))
                stats['present_empty'] += not row[0]
            stats.update(directory_tests=1, absent=row is None)
        rational = max(rational, rank([rows[x] for x in s], t))

        def select(source, panel, shore):
            kept = []
            for y in source:
                present = fetch(panel, y, h) is not None
                stats.update(entries=1, hits=present, misses=not present)
                if present:
                    kept.append(y)
            assert kept == sorted(set(source).intersection(shore))
            return len(source)*(h+1)

        cost = 0
        for x in s+t:
            cost += h+1
            cost += select(rows[x], directory, s)
            cost += select(cols[x], panels[t, s], t)
        assert cost == sum(width[x] for x in s+t)*(h+1)
        paths[s, t] = cost

    def visit(vs, d, k, q):
        if not d:
            assert len(vs) <= 1
            return 0, 0
        s, t = vs[:len(vs)//2], vs[len(vs)//2:]
        i, j = (rank([rows[x] for x in a], b, q) for a, b in ((s, t), (t, s)))
        assert max(i, j) <= rational
        l, a = visit(s, d-1, k+i, q)
        r, b = visit(t, d-1, k+j, q)
        mult = p*((k+2*i+1)+(k+2*j+1))
        logical = l+r+2*sum(width[x] for x in vs)*mult
        nodes = a+b+(paths[s, t]+paths[t, s])*mult
        assert nodes == logical*(h+1)
        return logical, nodes

    for q in primes:
        logical, nodes = visit(tuple(order), h, 0, q)
        assert logical <= 4*h*sum(width)*p*(h+2)*rational
        stats.update(schedules=1, logical=logical, nodes=nodes)
    stats.update(hosts=1, repeated=any(len(a) > len(b) for a, b in zip(raw, rows, strict=True)))


def main():
    stats, rng = Counter(), Random(182104)
    for n in range(5):
        edges = list(permutations(range(n), 2))
        for bits in range(1 << len(edges)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if bits >> i & 1:
                    raw[x].append(y)
            for row in raw:
                row.extend(row[::-2])
            check(raw, rng.sample(range(n), n), (3, 5), 3, stats)
    for n, p in ((5, 4), (8, 5), (9, 12), (16, 16), (17, 3)):
        raw = [[y for y in range(n) if x % 4 != y % 4] for x in range(n)]
        check(raw, list(range(n)), (2, 3, 5, 7), p, stats)
    assert stats['present_empty'] and stats['absent'] and stats['repeated']
    assert stats['hits']+stats['misses'] == stats['entries']
    print('Projection membership from the two directories', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
