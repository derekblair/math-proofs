"""Compare the guide search with layouts and test well-linked obstructions.

Directly verify witnesses for arbitrary equally large terminal subsets
on the smaller examples. All prescribed choices in different arms are
distinct separators. Arithmetic extrapolations are kept separate.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from jump_width_detour_replay import shores
from jump_width_holes_replay import adjacency
from jump_width_pockets_replay import oracle, pockets, verify
from jump_width_profiles_replay import bits, subsets
from jump_width_regions_replay import layout


def compare():
    stats = Counter()
    rng = Random(930196)
    for n in (5, 6, 7, 10):
        pairs = list(combinations(range(n), 2))
        for code in range(1024 if n == 5 else 36):
            prob = rng.uniform(.04, .65)
            edges = [e for i, e in enumerate(pairs)
                     if (code >> i & 1 if n == 5 else rng.random() < prob)]
            adj = adjacency(n, edges)
            g = {i: {v.bit_length()-1 for v in bits(adj[1 << i])} for i in range(n)}
            for t, p in ((0, 2), (1, 2), (1, n-1), (2, 3)):
                if not layout(adj, t, p):
                    stats['no layout'] += 1
                    continue
                stats['layouts'] += 1
                stats['beyond torso promise'] += not oracle(g, t, p)
                result = pockets(g, t, p, stats)
                assert result is not None
                verify(g, t, p, result, stats)
    assert stats['beyond torso promise'] and stats['balanced splits'] and stats['heavy splits']
    print('layout against guide', dict(sorted(stats.items())))


def check(k, arms, length, all_pairs):
    assert 2 <= arms <= k//6
    stats = Counter()
    n = 0

    def add(size):
        nonlocal n
        n += size
        return tuple(range(n-size, n))

    a, b, c, d = (add(s) for s in (k, k*k, k, k*k))
    edges = list(product(a, b)) + list(product(c, d))
    rows = []
    for i in range(arms):
        triple = slice(3*i, 3*i+3)
        path = [a[triple]] + [add(3) for _ in range(length-1)] + [c[triple]]
        for x, y in zip(path, path[1:]):
            edges.extend(product(x, y))
        rows.append(path)
    adj = adjacency(n, edges)
    live = sum(adj)
    assert min(m.bit_count() for m in adj.values()) >= 6
    assert min((adj[1 << x] & ((1 << (k+k*k))-1)).bit_count() for x in a+b) == k
    first = set(a) | (set(c) if length % 2 == 0 else set(d))
    first.update(v for path in rows for layer in path[2:-1:2] for v in layer)
    assert all((x in first) != (y in first) for x, y in edges)

    # Validate the central bag, both biclique branches and every arm.
    root = set(a[:3*arms] + c[:3*arms])
    children = []
    for small, large in ((a, b), (c, d)):
        children.append((set(small), [(set(small) | {x}, []) for x in large]))
    for path in rows:
        arm = []
        for x, y in zip(path, path[1:]):
            arm = [(set(path[0] + x + y), arm)]
        children.extend(arm)
    seen, uncovered = set(), {tuple(sorted(e)) for e in edges}
    stack = [(set(), (root, children))]
    while stack:
        parent, (bag, kids) = stack.pop()
        assert len(bag) <= k+1 and not (seen & bag) - parent
        seen.update(bag)
        uncovered.difference_update(combinations(sorted(bag), 2))
        stack.extend((bag, child) for child in kids)
    assert not uncovered and len(seen) == n

    for positions in product(range(1, length), repeat=arms):
        routes = {}
        for path, i in zip(rows, positions):
            for j in range(3):
                routes[path[i][j]] = [layer[j] for layer in reversed(path[:i+1])]
        s = sum(1 << x for x in routes)
        assert s.bit_count() == 3*arms and shores(adj, live, s) == [s, s]
        stats['cuts'] += 1
        tails = [v for route in routes.values() for v in route]
        assert len(set(tails)) == len(tails) and not set(tails).intersection(b)
        if not all_pairs:
            continue
        for left in subsets(s, 0):
            for right in subsets(s, 0):
                if left.bit_count() != right.bit_count():
                    continue
                paths = [[v.bit_length()-1] for v in bits(left & right)]
                for x, y, bridge in zip(bits(left & ~right), bits(right & ~left), b):
                    paths.append(routes[x.bit_length()-1] + [bridge] +
                                 routes[y.bit_length()-1][::-1])
                assert sum(1 << path[0] for path in paths) == left
                assert sum(1 << path[-1] for path in paths) == right
                flat = [x for path in paths for x in path]
                assert len(flat) == len(set(flat))
                assert all(adj[1 << x] & (1 << y) for path in paths
                           for x, y in zip(path, path[1:]))
                stats['linked pairs'] += 1
    assert stats['cuts'] == (length-1)**arms
    print('width, arms, length, order, witnesses', k, arms, length, n, dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    compare()
    for sample in ((12, 2, 3, True), (14, 2, 5, True), (18, 3, 4, False),
                   (24, 4, 6, False)):
        check(*sample)
