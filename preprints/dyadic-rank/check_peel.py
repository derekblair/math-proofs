"""Extract all closed blocks by two scans of named rows. Run with python3 -B.

Use exhaustive colourings as an independent oracle for the largest block
side. Compare directed sibling ranks at every cut of the same padded order.
The staircase tests measure counts and signed pins. Only the two small
delivery cases run the resident selector and the short modular writers.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_archive import c
from check_islands import five, separate, sequence, stairs
from check_joint import literal
from check_resident import dirty, layout
from check_shores import rank
from check_sides import measure
from check_twins import augment, automatic
from check_wire import unpack


def colour(raw):
    names = automatic(augment(raw, [False]*len(raw)), Counter())[0]
    same = [all(names[y] == names[row[0]] for y in row) for row in raw]
    return tuple(not (same[x] and all(same[y] for y in row)) for x, row in enumerate(raw))


def blocks(raw):
    return all(a == b or a.isdisjoint(b) for a, b in combinations(map(set, raw), 2))


def ranks(raw, order):
    rows = list(map(frozenset, raw))

    def visit(vs, height):
        if height:
            a, b = vs[:len(vs)//2], vs[len(vs)//2:]
            for left, right in ((a, b), (b, a)):
                yield rank([rows[x] for x in left], right)
            yield from visit(a, height-1)
            yield from visit(b, height-1)

    return tuple(visit(order, c(len(order))))


def hosts(limit, symmetric, rng):
    for n in range(limit+1):
        edges = list((combinations if symmetric else permutations)(range(n), 2))
        for mask in range(1 << len(edges)):
            raw = [[] for _ in range(n)]
            for j, (x, y) in enumerate(edges):
                if mask >> j & 1:
                    raw[x].extend([y]*(1+j % 3))
                    if symmetric:
                        raw[y].extend([x]*(2-j % 2))
            for row in raw:
                rng.shuffle(row)
            yield raw


def maximal(stats, rng):
    for raw in hosts(5, True, rng):
        n = len(raw)
        order = rng.sample(range(n), n)
        f = colour(raw)
        peeled, rest = separate(raw, f)
        assert blocks(peeled)
        d = ranks(rest, order)
        assert tuple(x+y for x, y in zip(ranks(peeled, order), d, strict=True)) == ranks(raw, order)
        stats.update(hosts=1, mixed=any(peeled) and any(rest), isolates=raw.count([]),
                     repeated=any(len(row) != len(set(row)) for row in raw))
        weights = [[(-2, 0, 1, 3)[(i+x) % 4] for x in range(n)] for i in range(3)]

        def counts(graph):
            return measure(graph, order, weights, stats, False)[0]

        left, right = counts(peeled), counts(rest)
        assert left[0] <= n+2*sum(map(len, peeled))
        valid = []
        for g in product((False, True), repeat=n):
            parts = separate(raw, g)
            stats['colourings'] += 1
            if parts is None or not blocks(parts[0]):
                continue
            valid.append(g)
            assert colour(parts[1]) == f
            assert separate(parts[1], colour(parts[1]))[1] == rest
            other = ranks(parts[1], order)
            assert all(a <= b for a, b in zip(d, other, strict=True))
            old_left, old_right = map(counts, parts)
            assert all(x <= y for x, y in zip(right, old_right, strict=True))
            extra = min(left)+min(right)-min(old_left)-min(old_right)
            assert extra <= n+2*sum(map(len, peeled))
            stats.update(valid=1, cuts=len(d), strict=sum(a < b for a, b in zip(d, other)),
                         strict_max=max(d, default=0) < max(other, default=0),
                         smaller_residual=min(right) < min(old_right), extra=extra > 0)
        assert f in valid and f == tuple(all(g[x] for g in valid) for x in range(n))
        # A second extraction removes no further arcs.
        assert not any(separate(rest, colour(rest))[0])


def examples(stats, _rng):
    # Interleave an edge and a triangle. Each crosses the root.
    raw = [[2], [3, 4], [0], [1, 4], [1, 3]]
    assert colour(raw) == (False, True, False, True, True)
    assert ranks(raw, range(5))[0] == 2
    assert max(ranks(separate(raw, colour(raw))[1], range(5))) == 1
    # K_{5,5} followed by K_4. Minimizing the residual can increase the pair.
    raw = [list(range(5, 10))]*5+[list(range(5))]*5
    raw.extend([y for y in range(10, 14) if y != x] for x in range(10, 14))

    def minima(f):
        return [min(measure(g, tuple(range(14)), [[1]*14]*5, stats, True)[0])
                for g in separate(raw, f)]

    assert minima((True,)*14) == [0, 135]
    assert minima(colour(raw)) == [110, 28]


def pins(raw, f, order, weights, evaluate, stats):
    total, exact = evaluate(raw, order, weights)
    parts = separate(raw, f)
    if parts is None:
        # Crossing. Check the unsplit five-way selection on the original lists.
        plan = five(raw, weights)
        assert (total, exact) == evaluate(plan[2], order, weights)
        stats.update(fallback=1, fallback_pins=len(raw)*len(weights))
        return
    halves = [evaluate(g, order, weights) for g in parts]
    assert sum(a for a, _ in halves) == total
    stats.update(closed=1, both_live=all(a for a, _ in halves))
    for j, x in product(range(len(weights)), order):
        value = exact[j, x]
        assert halves[f[x]][1][j, x] == value and halves[not f[x]][1][j, x] == 0
        stats.update(pins=1, negative=value < 0)


def directed(stats, rng):
    for raw in hosts(4, False, rng):
        weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(3)]
        pins(raw, colour(raw), range(len(raw)), weights, literal, stats)
        stats['hosts'] += 1


def symmetric_pins(raw, order, weights):
    """Enumerate only injections with all required arcs on symmetric supports."""
    graph = list(map(set, raw))
    total, exact = 0, Counter()
    for x, y in permutations(order, 2):
        for mid in permutations(graph[x] & graph[y], len(weights)-2):
            assignment = (x, y, *mid)
            value = prod(row[v] for row, v in zip(weights, assignment, strict=True))
            total += value
            for pin in enumerate(assignment):
                exact[pin] += value
    return total, exact


def mixed(stats, _rng):
    for r, t in product((2, 4), (2, 4, 8)):
        s, n = 4*t, 16*r*t
        raw = [list(range((x//s ^ r)*s, (1+(x//s ^ r))*s)) for x in range(n//2)]
        for start in range(n//2, n, 2*s):
            raw.extend([start+y for y in row] for row in stairs(s))
        f = colour(raw)
        assert f == (False,)*(n//2)+(True,)*(n//2)
        a, b = separate(raw, f)
        q = n//4
        swapped = tuple(x for j in (0, 2, 1, 3) for x in range(j*q, (j+1)*q))
        assert separate(raw, [int(x in swapped[n//2:]) for x in range(n)]) is None
        weights = [[-1 if flag else 1 for flag in f]]+[[1]*n]*4
        for order in (tuple(range(n)), swapped):
            assert max(ranks(raw, order)) == r and max(ranks(b, order)) == 1
            first, second = [measure(g, order, weights, stats, True)[0] for g in (a, b)]
            assert first[0] == n//2*(2*s+1)
            assert second[4] == n//2*(1+3**sum(range(max(2, 5-c(t)), 6)))
            stats.update(orders=1, reordered=order == swapped)
            if t == 2:
                pins(raw, f, order, weights, symmetric_pins, stats)


def delivery(stats, rng):
    # K_{2,3} and K_5 interleaved, then a directed crossing with a fallback.
    graph = [[2, 3, 4]]*2+[[0, 1]]*3+[[y for y in range(5, 10) if y != x] for x in range(5, 10)]
    order = (0, 5, 1, 6, 2, 7, 3, 8, 4, 9)
    mixed_graph = [[order.index(y) for y in graph[x]] for x in order]
    for raw, p in ((mixed_graph, 3), ([[1, 2], [2], [3], []], 1)):
        n, f = len(raw), colour(raw)
        parts = separate(raw, f)
        assert (parts is None) == (p == 1)
        weights = [[-1 if b else 1 for b in f]]+[[1]*n]*(p+1)
        plans = [five(g, weights) for g in parts or [raw]]
        expected = literal(raw, range(n), weights)[1]
        _, _, width, _, _, y, port = layout(weights)
        need = y+port if parts else port
        tape = sequence(plans, f, weights, dirty(rng, need), stats)
        assert len(tape) == need
        values = [x-(1 << (width-1)) for x, in unpack(tape[:y], (width,))]
        assert values == [expected[j, i] for j in range(p+2) for i in range(n)]
        stats.update(final_pins=len(values), final_negative=sum(x < 0 for x in values))
    assert stats['merged'] == stats['fallback_ok'] == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for check in (maximal, examples, directed, mixed, delivery):
        totals = Counter()
        check(totals, Random(182880))
        print(check.__name__, dict(totals))
