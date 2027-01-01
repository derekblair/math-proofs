"""Split signed instances into strong components before interval thinning.

Small orders use all subsets of bumps in literal linear extensions.
Selected cases compare numerical templates and the binary cursors.
The larger half graphs test the structure and separator bounds alone.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_active_sign_replay import (
    MISSING, NEG, NEG_ZERO, POISON, POS, ZERO, closure, covers, feasible,
    subsets, value, winners,
)
from jump_interval_replay import compare_packets, side, thin, width


layer_stats = Counter()


@cache
def split(n, rel, usable):
    steps = rel | {(y, x) for x, y in usable} | {(i, i) for i in range(n)}
    reach = closure(n, steps)
    past = [{y for y in range(n) if (y, x) in reach} for x in range(n)]
    block = [{y for y in past[x] if (x, y) in reach} for x in range(n)]
    levels = [n*len(past[i])+max(block[i]) for i in range(n)]
    same = frozenset((i, j) for i, j in reach if (j, i) in reach)
    assert same == {(i, j) for i, j in product(range(n), repeat=2)
                    if levels[i] == levels[j]}
    assert all(levels[x] <= levels[y] for x, y in reach)
    assert usable <= same

    local = rel & same
    assert closure(n, local) == local
    for x, y in local:
        for z in range(n):
            if (x, z) in rel and (z, y) in rel:
                assert (x, z) in local and (z, y) in local
    assert covers(n, local) == covers(n, rel) & same
    assert usable <= covers(n, local)

    active = frozenset(v for e in usable for v in e)
    original, cluster = thin(n, rel, active)
    reduced, new_cluster = thin(n, local, active)
    assert new_cluster <= cluster
    assert new_cluster <= max((len(b & active) for b in block), default=0)
    assert reduced <= original & same
    assert covers(n, reduced) <= covers(n, original) & same
    for cost in (width, side):
        assert cost(n, local) <= cost(n, rel)
        assert cost(n, reduced) <= cost(n, original)
    for r in (rel, original, local, reduced):
        assert side(n, r) <= width(n, r)
    # Any monotone labelling constant on usable edges can be compressed
    # into n levels. Check absorption after each such preliminary cut.
    if n <= 4:
        for c in product(range(n), repeat=n):
            if not all(c[x] <= c[y] for x, y in steps):
                continue
            assert all(c[x] == c[y] for x, y in same)
            prior = frozenset((x, y) for x, y in rel if c[x] == c[y])
            r = closure(n, {(x, y) for x, y in steps if c[x] == c[y]})
            assert {(x, y) for x, y in r if (y, x) in r} == same
            assert prior & same == local
            thinned = thin(n, prior, active)[0]
            assert covers(n, reduced) <= covers(n, thinned)
            layer_stats['maps'] += 1
            for cost in (width, side):
                a = min(cost(n, local), cost(n, reduced))
                b = min(cost(n, prior), cost(n, thinned))
                assert a <= b
                layer_stats[cost.__name__+' strict'] += a < b
    return local, reduced, original


def check(n, rel, weights, stats, packets=False):
    edges = covers(n, rel)
    usable = frozenset(e for e in edges if value(weights[e]) >= 0)
    local, reduced, original = split(n, rel, usable)
    base = feasible(n, rel)
    legal = {s for s in base if s <= usable}
    optimum, best = winners(base, weights)
    assert best <= legal
    for r in (local, reduced):
        # Only the interval step can create new covers. Don't read
        # potentially positive input weights outside the old covers.
        w = {e: weights[e] if e in edges else MISSING for e in covers(n, r)}
        assert {e for e in w if value(w[e]) >= 0} == usable
        selections = feasible(n, r)
        assert {s for s in selections if s <= usable} == legal
        assert winners(selections, w) == (optimum, best)
        if packets:
            compare_packets(n, rel, r, weights, w, best, stats)
            stats['packet comparisons'] += 1
    stats['instances'] += 1
    stats['signed zero'] += any(weights[e] == NEG_ZERO for e in edges)
    stats['split changes'] += rel != local
    stats['interval changes after split'] += local != reduced
    stats['both changes'] += rel != local and local != reduced
    stats['new covers'] += len(covers(n, reduced)-edges)
    stats['legal subsets'] += len(legal)
    stats['winners'] += len(best)
    stats['width improvements'] += (min(width(n, local), width(n, reduced)) <
                                    min(width(n, rel), width(n, original)))
    stats['side improvements'] += (min(side(n, local), side(n, reduced)) <
                                   min(side(n, rel), side(n, original)))
    return optimum, best


def controls(stats):
    # Deleting all negative covers loses the obstruction in this square.
    square = frozenset(product(range(2), range(2, 4)))
    diagonal = frozenset([(0, 2), (1, 3)])
    weights = {e: POS if e in diagonal else NEG for e in square}
    assert split(4, square, diagonal)[0] == square
    assert check(4, square, weights, stats, True)[0] == 2
    assert winners(feasible(4, diagonal), weights)[0] == 4

    # Two active covers compete with a path through two inactive
    # vertices. One external predecessor adds a strict cut.
    arcs = {(0, 1), (1, 4), (0, 2), (2, 3), (3, 4), (5, 0)}
    rel = closure(6, arcs)
    active = frozenset([(0, 1), (1, 4)])
    weights = {e: POS if e in active else NEG if e in arcs else POISON
               for e in product(range(6), repeat=2)}
    local, reduced, _ = split(6, rel, active)
    assert local != rel and local != reduced
    assert {(0, 3), (2, 4)} <= covers(6, reduced)
    assert check(6, rel, weights, stats, True)[0] == 2
    assert winners(feasible(6, reduced), weights)[0] > 2


def half_graphs():
    rng = Random(75196)
    for m in range(1, 8):
        n = 2*m
        names = list(range(n))
        rng.shuffle(names)
        rel = frozenset((names[i], names[j+m]) for i in range(m) for j in range(i, m))
        usable = frozenset((names[i], names[i+m]) for i in range(m))
        local, reduced, original = split(n, rel, usable)
        assert original == rel and local == reduced == usable
        assert side(n, rel) == (m+1)//2
        assert width(n, local) == side(n, local) == 1
        print('half graph', m, 'original side/width', side(n, rel), width(n, rel),
              'split side/width', side(n, local), width(n, local))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    tests = Counter()
    for n in range(6):
        orders = {closure(n, arcs) for arcs in subsets(tuple(combinations(range(n), 2)))}
        for rel in sorted(orders, key=sorted):
            tests['natural orders'] += 1
            edges = sorted(covers(n, rel))
            for words in product((NEG, NEG_ZERO, ZERO, POS), repeat=len(edges)):
                check(n, rel, dict(zip(edges, words)), tests,
                      n <= 3 or (n == 4 and all(t in (NEG, NEG_ZERO) for t in words)))
    assert tests['natural orders'] == 408 and tests['instances'] == 116934
    assert tests['width improvements'] and tests['side improvements']
    print('natural orders', dict(sorted(tests.items())))
    print('layers through four', dict(sorted(layer_stats.items())))
    cases = Counter()
    controls(cases)
    print('controls', dict(sorted(cases.items())))
    half_graphs()
