"""Hereditary separator lists, tested with every full-graph separation.

The exhaustive separation test is only a small-instance oracle. It never
recomputes linkage in a prefix. Reuse the old unfiltered heir and pivot
table, even for rows violating the selection predicate.
"""

from collections import Counter
from itertools import combinations
from random import Random

from jump_joint_replay import extensions, on_tape
from jump_profiles_replay import covers, orders, rename
from jump_width_completion_replay import exact_width, measure
from jump_width_detour_replay import candidate, minimal
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_inherit_replay import heir, small, tape
from jump_width_profiles_replay import bits, subsets


def splits(adj):
    """One orientation of every proper separation."""
    all_names = sum(adj)
    for x in subsets(all_names, 0):
        rest = all_names ^ x
        for left in subsets(rest, rest & -rest):
            right = rest ^ left
            if right and not neighbourhood(adj, left) & right:
                yield left, x, right


def passes(bag, tests):
    return all(min((bag & l).bit_count(), (bag & r).bit_count())
               <= (x & ~bag).bit_count() for l, x, r in tests)


def stream(adj, order, k, offer, keep, stats, audit=True):
    old, prev, rows = 0, set(), {0}
    for v in order:
        live = old | v
        cuts = offer(live, k)
        fresh = {heir(adj, old, v, b) for b in rows}
        for s in cuts:
            fresh.add(s | v)
            fresh.update(s | t for t in prev)
        rows = {b for b in fresh if b.bit_count() <= k+1}
        if audit:
            want = {b for b in small(live, k+1) if candidate(adj, live, b)}
            assert {b for b in want if keep(b)} <= rows
            stats['candidates absent'] += len(want - rows)
            stats['surplus'] += len(rows - want)
        stats['prefixes'] += 1
        stats['cuts used'] += len(cuts)
        old, prev = live, cuts
    return rows


def recover(n, edges, rng, stats):
    adj = adjacency(n, edges)
    tests = list(splits(adj))
    keep = {b for b in subsets(sum(adj), 0) if passes(b, tests)}
    assert all(b ^ v in keep for b in keep for v in bits(b))
    order = list(adj)
    rng.shuffle(order)
    stats['graphs'] += 1
    stats['separations'] += len(tests)
    stats['excluded subsets'] += (1 << n) - len(keep)

    def offer(live, k):
        cuts = {s for s in small(live, k) if minimal(adj, live, s)}
        stats['cuts skipped'] += len(cuts - keep)
        return cuts & keep

    optimum = exact_width(n, edges)
    for k in range(n+1):
        result = tape(adj, stream(adj, order, k, offer, keep.__contains__, stats))
        if result is not None:
            assert k == optimum == measure(n, edges, result)
            stats['records'] += len(result)
            return result
        assert k < optimum
        stats['negative'] += 1
    raise AssertionError('no feasible budget')


def main():
    rng = Random(19693)
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [pair for i, pair in enumerate(pairs) if code >> i & 1]
            recover(n, edges, rng, stats)
    print('all labelled graphs through five', dict(sorted(stats.items())))
    stats = Counter()
    for n in range(7):
        for source in orders(n):
            p = list(range(n))
            rng.shuffle(p)
            order = rename(source, p)
            arcs = covers(n, order)
            result = recover(n, arcs, rng, stats)
            jumps, word = on_tape(n, order, arcs, result)
            valid = list(extensions(n, order))
            best, neg_tag = min((j, -tag) for j, tag, _ in valid)
            assert best == jumps and (jumps, -neg_tag, word) in valid
    assert stats['graphs'] == 5232
    print('shuffled orders through six, both optima and tie tag', dict(sorted(stats.items())))

    # The examples are tested at the known width and at a higher cutoff
    # to force some genuine separators and some candidates out of the lists.
    stats = Counter()
    for r in (4, 5, 6, 7):
        edges = [(0, i) for i in range(2, 2+r)] + [(i, 1) for i in range(2, 2+r)]
        adj = adjacency(2+r, edges)
        tests = list(splits(adj))
        keep = lambda b: passes(b, tests)
        for k in (2, r):
            def offer(live, budget):
                cuts = {s for s in small(live, budget) if minimal(adj, live, s)}
                good = {s for s in cuts if keep(s)}
                stats['cuts skipped'] += len(cuts - good)
                return good
            rows = stream(adj, list(reversed(adj)), k, offer, keep, stats)
            assert measure(2+r, edges, tape(adj, rows)) <= k
    assert stats['cuts skipped'] and stats['candidates absent']
    print('parallel pairs, two budgets', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
