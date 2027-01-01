"""Compare three counts and exercise a family where the smallest exceeds rQ."""
from collections import Counter
from itertools import permutations
from math import perm
from random import Random

from check_archive import c
from check_choice import choose
from check_local import visit
from check_rank_scale import scale
from check_shores import literal, paths
from check_twins import augment, automatic


def volume(raw):
    n = len(raw)
    closed, _ = automatic(augment(raw, [True]*n), Counter())
    flags = [any(closed[x] == closed[y] for y in row) for x, row in enumerate(raw)]
    data = augment(raw, flags)
    left, right = automatic(data, Counter())
    classes = [len(set(labels)) for labels in (left, right)]
    assert classes == [len(set(map(frozenset, sets))) for sets in data[1:]]
    return (n+1)*classes[0]*classes[1]


def compare(raw, rows, stats):
    n, p = len(raw), len(rows)-2
    order = tuple(range(n))
    graph, walk, w, mass, units = choose(raw, order, rows, Counter())
    v = volume(raw)
    route = 'rectangle' if v <= min(w, mass) else 'walk' if walk else 'keyed'
    best = min(v, w, mass)
    assert route == ('rectangle', 'walk', 'keyed')[(v, w, mass).index(best)]
    assert n+1+sum(map(len, raw))+best <= units
    stats.update([route])
    stats.update(ties=sum(x == best for x in (v, w, mass)) > 1)
    if n <= 8:
        args = order, paths(p), [set(order)]*(p+2), rows
        total, pins = literal(raw, *args)
        assert (total, pins) == literal(graph, *args)
        stats.update(pins=len(pins), negative=sum(x < 0 for x in pins))
        if n >= 5:
            assert total != 0
    return route, (v, w, mass), graph


def examples(stats):
    rng = Random(840182)
    for n in range(5):
        edges = list(permutations(range(n), 2))
        for key in range(1 << len(edges)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if key >> i & 1:
                    raw[x].extend([y]*(1+i % 3))
            rows = [[rng.choice((-2, 0, 1)) for x in raw] for j in range(5)]
            compare(raw, rows, stats)
    for n in (7, 8):
        rows = [[-1]*n]+[[1]*n for _ in range(4)]
        for missing, route in ((False, 'rectangle'), (True, 'walk')):
            raw = [[y for y in range(n) if x != y and not (missing and (x-y) % n in (1, n-1))]
                   for x in range(n)]
            assert compare(raw, rows, stats)[0] == route


def gap(stats):
    for r in range(1, 33):
        for p in range(3, 15):
            b = 2*r+1
            m = b**p
            s = 2*m
            n = 4*r*s
            e = n//2*(s+1)
            v = (n+1)*(r*s+2*r)**2
            w = n//2*s**2
            mass = (1 << c(n))*b**(2+p)
            q = e*r+(n+1)*scale(r, p)
            assert r*q < n*b**2*m <= mass < w < v
            assert 2*r*s*(s-1)*perm(s, p) > 0
            stats['arithmetic'] += 1
            if n > 512:
                continue
            raw = [[] for _ in range(n)]
            for x in range(r*s):
                start = n//2+(x//s)*s
                for y in range(start, start+s):
                    raw[x].append(y)
                    raw[y].append(x)
            for start in (r*s, 3*r*s):
                for x in range(start, start+r*s):
                    raw[x].append(x ^ 1)
            order = tuple(range(n))
            assert sum(map(len, raw)) == e
            assert visit(raw, order, c(n), p+2, Counter())[3] == r
            route, counts, kept = compare(raw, [[1]*n for _ in range(p+2)], stats)
            assert counts == (v, w, mass) and route == 'keyed'
            assert kept == [row if len(row) == s else [] for row in raw]
            assert volume(kept) == (n+1)*b**2 <= q
            stats.update(materialized=1, injections=2*r*s*(s-1)*perm(s, p))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    totals = Counter()
    examples(totals)
    gap(totals)
    assert min(totals[k] for k in ('rectangle', 'walk', 'keyed', 'negative', 'materialized'))
    print('three counts', dict(totals))
