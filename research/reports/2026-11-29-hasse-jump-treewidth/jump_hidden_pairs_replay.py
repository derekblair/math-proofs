"""Test the two hidden parameters on bare numbered orders.

Enumerating every subset of transitive shortcuts above each labelled Hasse
diagram generates each acyclic cross graph exactly once. Find a minimum
deletion of copies directly, allowing unpaired deletions, and compare with
the minimum on the projected order. The reverse bound is for cover lifts.
"""

from collections import Counter
from itertools import combinations

from jump_intrinsic_stars_replay import bare_count
from jump_modulator_replay import orders, subsets, optima
from jump_pair_stars_replay import paired, project, hasse, geometry, uniform


def distance(n, covers):
    return next(len(s) for s in subsets(range(n)) if uniform(covers, s))


def forest_four(adj, deleted):
    # Check each component by edge count, then sweep from a farthest
    # vertex in the tree. A second sweep measures its diameter.
    remaining = (1 << len(adj)) - 1
    for v in deleted:
        remaining ^= 1 << v
    while remaining:
        level = remaining & -remaining
        seen = degree = 0
        while level:
            far = level & -level
            seen |= level
            nxt = 0
            while level:
                bit = level & -level
                active = adj[bit.bit_length() - 1] & remaining
                degree += active.bit_count()
                nxt |= active
                level ^= bit
            level = nxt & ~seen
        if degree != 2 * (seen.bit_count() - 1):
            return False
        remaining &= ~seen
        unseen = seen
        for _ in range(5):
            unseen &= ~far
            if not unseen:
                break
            nxt = 0
            while far:
                bit = far & -far
                nxt |= adj[bit.bit_length() - 1]
                far ^= bit
            far = nxt & unseen
        if unseen:
            return False
    return True


def minimum(n, edges, stats):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    for gone in subsets(range(n)):
        stats['deletion trials'] += 1
        valid = forest_four(adj, gone)
        if n <= 8:
            forest, diameter = geometry(n, edges, gone)
            assert valid == (forest and diameter <= 4)
            stats['independent checks'] += 1
        if not valid:
            continue
        forest, diameter = geometry(n, edges, gone)
        assert forest and diameter <= 4
        return gone
    raise AssertionError('Deleting all vertices must succeed')


def exhaustive():
    stats = Counter()
    for n, expected in enumerate((1, 1, 3, 25, 543, 29281)):
        before = stats['DAGs']
        for order in orders(n):
            covers = hasse(n, order)
            delta = distance(n, covers)
            stats['orders'] += 1
            if n <= 4:
                extensions = bare_count(n, order)
                mask = sum(1 << (2*n*(2*i) + 2*i + 1) for i in range(n))
            for extra in subsets(sorted(order - covers)):
                edges = paired(n, covers.union(extra))
                assert project(n, edges) == order
                best = minimum(2 * n, edges, stats)
                owners = {i // 2 for i in best}
                assert uniform(covers, owners)
                assert delta <= len(owners) <= len(best)
                if not extra:
                    assert len(best) <= 2 * delta
                    base = len(best)
                    stats['positive lower tight'] += delta > 0 and delta == base
                    stats['positive upper tight'] += delta > 0 and 2 * delta == base
                else:
                    assert len(best) >= base
                    stats['shortcut cases'] += 1
                    stats['above twice projected'] += len(best) > 2 * delta
                    stats['strict increase'] += len(best) > base
                if n <= 4:
                    assert optima(2*n, edges) == (max(0, n - 1), extensions, mask)
                    stats['counts'] += 1
                stats['DAGs'] += 1
                stats['singleton optimum'] += len(best) == 1
        assert stats['DAGs'] - before == expected
    return stats


def controls():
    stats = Counter()
    # Centre 2 has one arm of length two and one of length one on each
    # side. The lifted tree contains two disjoint six-edge paths.
    arms = {(0, 1), (1, 2), (2, 3), (3, 4), (5, 2), (2, 6)}
    lifted = paired(7, arms)
    assert hasse(7, project(7, lifted)) == arms
    assert distance(7, arms) == 1
    assert len(minimum(14, lifted, stats)) == 2
    for gone in [()] + list(combinations(range(14), 1)):
        assert geometry(14, lifted, gone)[1] > 4
    assert geometry(14, lifted, [4, 5]) == (True, 3)
    # Deleting one copy can suffice even though an owner has two copies.
    chain = {(0, 1), (1, 2)}
    assert distance(3, chain) == len(minimum(6, paired(3, chain), stats)) == 1
    # Adding all shortcuts across a common centre creates a K_(m+1,m+1).
    for m in range(1, 7):
        n = 2 * m + 1
        left = range(m)
        right = range(m + 1, n)
        covers = {(i, m) for i in left} | {(m, j) for j in right}
        full = covers | {(i, j) for i in left for j in right}
        assert distance(n, covers) == 1 and hasse(n, full) == covers
        assert len(minimum(2 * n, paired(n, covers), stats)) == 1
        edges = paired(n, full)
        gone = [2 * i for i in left]
        assert project(n, edges) == full
        forest, diameter = geometry(2 * n, edges, gone)
        assert forest and diameter <= 4
        assert all((2 * i, 2 * j + 1) in edges for i in range(m + 1) for j in range(m, n))
        assert len(minimum(2 * n, edges, stats)) == m
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Re-run with assertions enabled')
    print('Tight factors and shortcut controls', dict(controls()))
    print('All acyclic cross graphs through five owners', dict(exhaustive()))
