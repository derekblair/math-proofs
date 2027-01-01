"""Degree pruning, the two obstructions and a change of vertex order."""
from collections import Counter
from itertools import permutations
from random import Random

from check_archive import c
from check_local import visit
from check_prune import masks, scan
from check_rank_scale import scale
from check_shores import literal, paths


def family(stats):
    rng = Random(18283)
    for r in range(3, 25):
        n = 2*r
        vs = rng.sample(range(n), n)
        a, b = vs[:r], vs[r:]
        pair = dict(zip(vs, b+a, strict=True))
        adjacent = tuple(v for x in a for v in (x, pair[x]))
        matching = [[pair[x]] for x in range(n)]
        dense = [[y for y in vs if y != x and y != pair[x]] for x in range(n)]
        e = sum(map(len, dense))
        assert e == n*(n-2)
        for p in range(3, min(n-2, 9)+1):
            k = p+2
            rows = [[rng.choice((-2, 1, 3)) for _ in vs] for _ in range(k)]
            empty = scan(matching, masks(matching, rows))[0]
            assert empty == [[] for _ in vs]
            assert visit(empty, vs, c(n), k, Counter())[0][k] == 1 << c(n)
            kept = scan(dense, masks(dense, rows))[0]
            assert kept == dense
            colors = {frozenset()}
            for side, other in ((a, b), (b, a)):
                for x in side:
                    colors.add(frozenset(kept[x]).intersection(other))
            assert len(colors) == n+1
            q = e*r+(n+1)*scale(r, p)
            wide, size, _, measured, *_ = visit(kept, vs, c(n), k, Counter())
            assert measured == r and r*q < (n+1)**k <= size[k]
            narrow, _, _, _, *_ = visit(kept, adjacent, c(n), k, Counter())
            assert narrow[k] < wide[k]
            stats.update(crossings=1, reduced=1, strict_order=1,
                         fits_crossing=wide[k] <= (1 << c(n))+q,
                         fits_adjacent=narrow[k] <= (1 << c(n))+q)
            if n <= 8 and p == 3:
                ones = [[1]*n for _ in range(k)]
                total, profile = literal(dense, vs, paths(p), [set(vs)]*k, ones)
                assert total > 0 and all(x > 0 for x in profile)
                stats.update(positive_entries=len(profile), injections=total)


def filtered(stats):
    rng = Random(83)
    for n in (5, 6, 7):
        vs = tuple(range(n))
        arcs = tuple(permutations(vs, 2))
        for p in range(3, n-1):
            for iteration in range(24):
                k = p+2
                graph = [[] for _ in vs]
                for x, y in arcs:
                    if rng.randrange(8) < 4+iteration % 5:
                        graph[x].extend([y]*(1+rng.randrange(3)))
                weights = [[rng.choice((-3, -1, 0, 2)) for _ in vs] for _ in range(k)]
                kept = scan(graph, masks(graph, weights))[0]
                args = (vs, paths(p), [set(vs)]*k, weights)
                a, profile = literal(graph, *args)
                assert literal(kept, *args) == (a, profile)
                assert all(sum(profile[i*n:(i+1)*n]) == a for i in range(k))
                stats.update(signed=1, pruned=kept != graph, entries=len(profile),
                             nonzero=sum(x != 0 for x in profile), sums=k)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    family(counts)
    filtered(counts)
    print('crossing pairs', dict(counts))
