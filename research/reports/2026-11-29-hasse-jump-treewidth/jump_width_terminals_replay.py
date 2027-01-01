"""Branch once per visited set using the first short terminal pair.

No centre has to reach every contact. Compare arbitrary unfiltered
leaves, filtered separator lists and independent guide totals. Test
every prefix separately; none of the oracles guides the branching.
"""
from collections import Counter
from itertools import combinations

from jump_width_census_replay import census
from jump_width_detour_replay import residual, shores
from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_inherit_replay import small
from jump_width_profiles_replay import bits


def generate(adj, live, k, r, d, stats):
    limit = 2*d + 1
    possible = list(small(live, r))
    out = set()
    for left in possible:
        for right in possible:
            # Both centres of a target cut lie on different full sides.
            if left & right or neighbourhood(adj, left) & right:
                continue
            todo, visits, leaves = [0], 0, set()
            pairs = [(a, b) for a in bits(left) for b in bits(right)]
            while todo:
                deleted = todo.pop()
                visits += 1
                for a, b in pairs:
                    path = residual(adj, live ^ deleted, a, b)
                    if path is None or path.bit_count() > limit:
                        stats['long'] += path is not None
                        continue
                    if deleted.bit_count() < k:
                        todo.extend(deleted | x for x in bits(path))
                    break
                else:
                    leaves.add(deleted)
            assert visits <= (k+1)*limit**k
            assert len(leaves) <= limit**k
            out.update(leaves)
            stats['visits'] += visits
    assert len(out) <= (live.bit_count()+1)**(2*r)*limit**k
    return out


def packed(adj, side, cut, r, d):
    choices = list(bits(neighbourhood(adj, cut) & side))
    balls = {}
    for u in choices:
        seen = u
        for _ in range(d):
            seen |= neighbourhood(adj, seen) & side
        balls[u] = seen
    return not any(all(not balls[u] & v for u, v in combinations(group, 2))
                   for group in combinations(choices, r+1))


def check(adj, tree, live, k, r, d, stats):
    leaves = generate(adj, live, k, r, d, stats)
    emitted = {}
    for s in leaves:
        f = shores(adj, live, s).count(s)
        if f >= 2:
            emitted[s] = f*(f-1)
    expected = set()
    premise = True
    for s in small(live, k):
        sides = [c for c in components(adj, live ^ s)
                 if neighbourhood(adj, c) & live == s]
        if len(sides) < 2:
            continue
        expected.add(s)
        if sum(packed(adj, side, s, r, d) for side in sides) >= 2:
            assert s in emitted
            stats['covered by packing'] += 1
        else:
            premise = False
    mass = census(adj, tree, live, k)
    assert set(emitted) <= expected
    assert (sum(emitted.values()) == mass) == (set(emitted) == expected)
    assert not premise or sum(emitted.values()) == mass
    stats['trials'] += 1
    stats['surplus'] += len(leaves)-len(emitted)
    stats['missed'] += len(expected)-len(emitted)
    stats['certified despite failed premise'] += not premise and set(emitted) == expected
    return len(emitted), len(expected)


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [p for j, p in enumerate(pairs) if code >> j & 1]
            adj = adjacency(n, edges)
            tree = guide(n, edges, 1)
            for i in range(n+1):
                for r, d in ((1, 0), (2, 0), (1, 1)):
                    check(adj, tree, (1 << i)-1, 2, r, d, stats)
    assert stats['missed'] and stats['surplus'] and stats['certified despite failed premise']
    print('all prefixes through five', dict(sorted(stats.items())))

    stats = Counter()
    for n in (6, 10, 16):
        edges = [(i, (i+1) % n) for i in range(n)]
        adj = adjacency(n, edges)
        tree = guide(n, edges, 2)
        counts = []
        for r in (1, 2):
            m, expected = check(adj, tree, (1 << n)-1, 2, r, 0, stats)
            assert expected == n*(n-3)//2
            counts.append(m)
        assert counts == [0, expected]
        print('cycle vertices / one centre / two centres', n, *counts)
    print('cycle checks', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
