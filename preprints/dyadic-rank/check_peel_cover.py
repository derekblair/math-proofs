"""Bound residuals by cutting at blank splits. Run with python3 -B.

The finite tests compute the five counts on raw hosts. At large scale
only the integer inequalities are tested, without building the graphs.
"""
from collections import Counter
from itertools import product
from random import Random

from check_archive import c
from check_islands import separate, stairs
from check_peel import blocks, colour, hosts, ranks
from check_rank_scale import scale
from check_shores import rank
from check_sides import measure
from check_trace import degree


def cover(graph, order, k, z, stats):
    """Return whole-tree rank and trace bounds and their tiled versions."""
    rows = list(map(frozenset, graph))

    def visit(vs, h):
        if not h:
            return 0, 0, 1, 1
        a, b = vs[:len(vs)//2], vs[len(vs)//2:]
        d = q = 0
        for left, right in ((a, b), (b, a)):
            family = {rows[x].intersection(right) for x in left}
            d = max(d, rank(family, right))
            q = max(q, len(family - {frozenset()}))
        assert q <= 2**d-1
        blank = q == 0
        dl, ql, al, bl = visit(a, h-1)
        dr, qr, ar, br = visit(b, h-1)
        d, q = max(d, dl, dr), max(q, ql, qr)
        full = (1 << h)*(1+z*(2**d-1))**degree(k)
        trace = (1 << h)*(1+z*q)**degree(k)
        first, second = (al+ar, bl+br) if blank else (full, trace)
        assert second <= first <= full and second <= trace <= full
        stats.update(forks=blank, strict=first < full, trace_saving=second < first)
        return d, q, first, second

    return visit(order, c(len(graph)))


def witness(raw, order, weights, f, stats):
    n, k, e = len(raw), len(weights), sum(map(len, raw))
    g = colour(raw)
    left, right = separate(raw, g)
    u, v = separate(raw, f)
    assert blocks(u)
    assert all(y or not x for x, y in zip(g, f, strict=True))

    def units(rows):
        return n+1+sum(map(len, rows))+min(measure(rows, order, weights, stats, False)[0])

    auto = units(left)+units(right) if any(left) and any(right) else units(raw)
    assert auto <= 3*(units(u)+units(v))
    nums, kept, _ = measure(v, order, weights, stats, False)
    assert auto <= 3*n+2+e+2*sum(map(len, left))+min(nums)
    for z in (6, 2) if kept == v else (6,):
        d, _, a, b = cover(v, order, k, z, stats)
        assert nums[-1] <= b <= a <= (1 << c(n))*(1+z*(2**d-1))**degree(k)
        assert auto <= 3*n+2+3*e+b
        stats.update(covers=1, stable=z == 2, equality=b == nums[-1], active=bool(d))
    stats.update(witnesses=1, different=g != f, pruned=kept != v)


def grids(stats):
    rng = Random(182882)
    for raw in hosts(5, True, rng):
        n = len(raw)
        order = rng.sample(range(n), n)
        weights = [[rng.choice((-2, 0, 1, 3)) for _ in order] for _ in range(rng.randint(3, 6))]
        for f in {colour(raw), (True,)*n}:
            witness(raw, order, weights, f, stats)
    for n in range(6, 26):
        for _ in range(10):
            order = rng.sample(range(n), n)
            raw = [[] for _ in order]
            cut = rng.randrange(n//2+1)
            for group in (order[:cut], order[cut:n//2], order[n//2:]):
                for j, x in enumerate(group):
                    for y in group[:j]:
                        if rng.randrange(2):
                            raw[x].append(y)
                            raw[y].extend([x]*rng.randint(1, 2))
            weights = [[rng.choice((-3, -1, 0, 1)) for _ in order] for _ in range(5)]
            witness(raw, order, weights, (True,)*n, stats)
    assert stats['strict'] and stats['trace_saving'] and stats['different'] and stats['pruned']


def swapped(stats):
    for r, t in product((2, 4), (2, 4, 8)):
        s, n = 4*t, 16*r*t
        graph = [list(range((x//s ^ r)*s, (1+(x//s ^ r))*s)) for x in range(n//2)]
        for start in range(n//2, n, 2*s):
            graph.extend([start+y for y in row] for row in stairs(s))
        order = tuple(x for j in (0, 2, 1, 3) for x in range(j*n//4, (j+1)*n//4))
        weights = [[1]*n]*5
        f = (False,)*(n//2)+(True,)*(n//2)
        assert colour(graph) == f
        v = separate(graph, f)[1]
        witness(graph, order, weights, f, stats)
        for z in (2, 6):
            assert cover(v, order, 5, z, stats)[2:] == (n//2*(1+(z+1)**14),)*2
            stats['quarters'] += 1
        for triple in (False, True):
            if triple:
                for x in range(n//4):
                    j = (x//(s//2) ^ 1)*(s//2)
                    graph[x].extend(range(j, j+s//2))
                assert all(colour(graph))
                rows = list(map(set, graph))
                bad = {x for x in range(n) if any(rows[y] != rows[graph[x][0]] for y in rows[x])}
                assert all(x in bad or bad & rows[x] for x in range(n))
            assert max(ranks(graph, order)) == r
            nums, kept, _ = measure(graph, order, weights, stats, True)
            i, u, v, w, mass = nums
            assert graph == kept and u == v == (n+1)*(r*(2+triple)+n//8)**2
            assert sum(map(len, graph)) == n*(s*(6+triple)//8+1)
            assert i == r*(72*sum(j*j for j in range(1, t+1)) +
                           (8*s+10*s*s if triple else 2*s*(1+2*s)))
            assert w == r*(128*sum(j*j for j in range(1, t+1)) +
                           (13*s**3//4 if triple else 2*s**3))
            assert n*(2*r+1)**5 <= mass <= 3**14*n*r**5
            stats.update(graphs=1, blocked=triple)


def numeric(stats):
    for r in list(range(8, 1025))+[2**j for j in range(11, 51)]:
        n = 32*r**4
        for z, threshold in ((2, 32), (6, 512)):
            e = n*(6*r**3+1)
            a = (1+(z+1)**14)//2
            if r >= threshold:
                assert 3*n+2+3*e+n*a <= e*r
                stats['paid'] += 1
        for extra in (0, 1):
            e = n*((6+extra)*r**3+1)
            quota = e*r+(n+1)*scale(r, 3)
            assert r*quota <= (7+extra)*n*r**5
            stats['scale'] += 1
            if r >= 2**23:
                assert r*quota < 16*n*r**5 < n*(2*r+1)**5 <= 3**14*n*r**5 < n*r**6
                stats['gap'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for check in (grids, swapped, numeric):
        totals = Counter()
        check(totals)
        print(check.__name__, dict(totals))
