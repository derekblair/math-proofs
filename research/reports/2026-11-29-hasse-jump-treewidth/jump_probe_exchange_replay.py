"""Search by deleting representatives, without tracking pivot labels.

Mirror Probe.seek and Probe.back. Reachability is computed on the
original family. During a path check every intermediate family and
the span inclusions for *all* untouched representatives beyond its
layer. Compare the final answer to the labelled elimination routine.
"""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import and_
from random import Random

from jump_probe_certificate_replay import dimension, valid, vertices
from jump_terminal_cut_replay import exterior_basis, minimum_cut


def check(rows, left, right, stats, rng=None, seed_units=False):
    n = len(rows)
    full = (1 << n)-1
    fixed = set(vertices(left))
    free = set(vertices(full ^ (left | right)))

    def tags(names):
        return [(v, b) for v in sorted(names) for b in (0, 1)]

    def vector(p):
        v, b = p
        return rows[v] if b else 1 << v

    @cache
    def rank(pool):
        return dimension(map(vector, sorted(pool)))

    def spans(pool, p):
        return rank(pool | {p}) == rank(pool)

    def choose(options):
        if len(options) > 1:
            stats['ties'] += 1
        return rng.choice(options) if rng else options[0]

    candidates = tags(fixed)
    if rng:
        rng.shuffle(candidates)
    base = frozenset()
    for p in reversed(candidates):
        if not spans(base, p):
            base = base | {p}
    assert all(spans(base, p) for p in candidates)
    picked = base
    if seed_units:
        for i in sorted(free):
            if not spans(picked, (i, 0)):
                picked = picked | {(i, 0)}

    def matching(pool):
        assert base <= pool and rank(pool) == len(pool)
        names = [i for i, b in pool - base]
        assert len(set(names)) == len(names) and set(names) <= free

    for turn in range(n+1):
        stats['rounds'] += 1
        matching(picked)
        layers = [free - {i for i, b in picked}]
        for depth in range(n+1):
            stats['layers'] += 1
            reached = layers[-1]
            hit = [p for p in tags(reached) if not spans(picked, p)]
            if hit:
                end = choose(hit)
                break
            added = {q[0] for q in picked - base if q[0] not in reached and
                     any(not spans(picked - {q}, p) for p in tags(reached))}
            if not added:
                side = left | sum(1 << x for x in reached)
                near = exterior_basis(rows, side)
                far = exterior_basis(rows, full ^ side)
                assert valid(rows, left, right, (side, near, far, picked))
                other, price = minimum_cut(rows, left, right)
                assert price == near.bit_count() and side == other
                forced = left
                for x in vertices(full ^ left):
                    _, new = minimum_cut(rows, left, right | (1 << x))
                    assert new >= price
                    if new > price:
                        forced |= 1 << x
                        stats['strict exclusions'] += 1
                    stats['exclusions'] += 1
                assert forced == side
                if n <= 9:
                    opt = [a for a in range(full+1) if a & left == left and not a & right and
                           dimension(rows[x] & ~a for x in vertices(a)) == price]
                    assert opt and side == reduce(and_, opt)
                    stats['multiple minima'] += len(opt) > 1
                    stats['minimizers'] += len(opt)
                stats['cuts'] += 1
                stats['max rounds'] = max(stats['max rounds'], turn+1)
                return
            layers.append(reached | added)
        else:
            raise AssertionError('Layer bound exceeded')

        def back(i, x):
            assert x in layers[i]
            if not i:
                pool = picked
            elif x in layers[i-1]:
                pool = back(i-1, x)
            else:
                q, = [q for q in picked if q[0] == x]
                p = choose([p for p in tags(layers[i-1]) if not spans(picked - {q}, p)])
                prev = back(i-1, p[0])
                assert q in prev and not spans(prev - {q}, p)
                pool = (prev - {q}) | {p}
                stats['swaps'] += 1
            matching(pool)
            assert len(pool) == len(picked) and all(v != x for v, b in pool)
            assert all(spans(picked, p) for p in pool)
            for q in picked - base:
                if q[0] not in layers[i]:
                    assert q in pool and all(spans(picked - {q}, p) for p in pool - {q})
                    stats['deletion inclusions'] += 1
            return pool

        moved = back(depth, end[0])
        assert not spans(moved, end)
        picked = moved | {end}
        stats['gains'] += 1
        stats['longest path'] = max(stats['longest path'], depth)
    raise AssertionError('Augmentation bound exceeded')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    rng = Random(196803)
    for n in range(5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            rows = [0]*n
            for i in vertices(mask):
                u, v = edges[i]
                rows[u] |= 1 << v
                rows[v] |= 1 << u
            for a in range(1 << n):
                for b in range(1 << n):
                    if not a & b:
                        check(rows, a, b, stats)
                        check(rows, a, b, stats, rng)
            stats['graphs'] += 1
    print('two runs per terminal split through four vertices', dict(sorted(stats.items())))
    stats = Counter()
    for n in range(5, 10):
        for _ in range(10):
            rows = [0]*n
            for u, v in combinations(range(n), 2):
                if rng.getrandbits(1):
                    rows[u] |= 1 << v
                    rows[v] |= 1 << u
            for _ in range(32):
                a = rng.getrandbits(n)
                check(rows, a, rng.getrandbits(n) & ~a, stats, rng)
            stats['graphs'] += 1
    print('seeded graphs through nine vertices', dict(sorted(stats.items())))
    stats = Counter()
    for n in (4, 8, 16, 24):
        rows = [((1 << i) >> 1) | ((2 << i) & ((1 << n)-1)) for i in range(n)]
        check(rows, 1, 1 << (n-1), stats, seed_units=True)
        assert stats['longest path'] == n-3
    print('unit-seeded paths', dict(sorted(stats.items())))
