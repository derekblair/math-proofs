"""Executable guide from the graph alone, with an independent layout oracle.

Use the ordered high-arc list of network, least-neighbour growth, sorted
pair keys and last occurrences of equal components. Charge both forests
and all siblings even where an implementation could stop earlier.
"""

from collections import Counter
from functools import cache
from itertools import combinations, islice

from jump_guide_first_replay import colourings, cuts
from jump_guide_recover_replay import bag, connected, covers, linked, names, sized
from jump_guide_residual_replay import search, SOURCE, SINK
from jump_guide_search_replay import all_subsets, separated, side, thin
from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import bits


def has_layout(adj, t, p):
    """Subset DP over every binary split, independent of the guide tests."""
    n = len(adj)

    @cache
    def possible(region):
        if region.bit_count() <= p:
            return True
        return any(allowed(left) and allowed(region ^ left)
                   for left in all_subsets(region) if left and left < (region ^ left))

    @cache
    def allowed(region):
        return thin(adj, region, t, n) and possible(region)

    return possible(sum(adj))


def first(adj, region, marks, t, stats):
    results = set()

    def out(v):
        return v << (len(adj)+2)

    for z, a, b in colourings(marks):
        stats['assignments'] += 1
        k = t - z.bit_count()
        if k < 0 or max(a.bit_count(), b.bit_count()) > 3*t:
            continue
        active = region & ~z
        high = [(SOURCE, v << 2) for v in bits(a)]
        high += [(out(v), SINK) for v in bits(b)]
        high += [(v << 2, out(v)) for v in bits(active & marks)]
        high += [(out(u), v << 2) for u in bits(active) for v in bits(adj[u] & active)]
        edges = high * (t+1) + [(v << 2, out(v)) for v in bits(active & ~marks)]
        arcs = [(x, y, i) for i, (x, y) in enumerate(edges)]
        stats['arcs'] += len(arcs)
        best = next((x.bit_count() for x in cuts(region & ~marks, k)
                     if separated(adj, active & ~x, a, b)), None)
        for sent in range(k+1):
            start, reached, arcs, probes, restores = search(arcs, SOURCE)
            stats['arc work'] += probes + restores
            if start is None:
                x = sum(v for v in bits(active) if reached & (v << 2)
                        and not reached & out(v))
                assert sent == best == x.bit_count()
                assert not x & marks and separated(adj, active & ~x, a, b)
                results.add((z | x, 0))
                break
        else:
            assert best is None
    return results


def grow(adj, active, y, p):
    reached = y
    for _ in range(p):
        new = 0
        for v in bits(reached):
            new |= adj[v]
        new &= active & ~reached
        reached |= new & -new
    assert reached.bit_count() == min(p+1, side(adj, active, y).bit_count())
    return reached


def second(adj, region, marks, t, p, stats):
    results = set()

    def visit(protected, deleted, k):
        stats['visits'] += 1
        for y in bits(protected):
            grown = grow(adj, region & ~deleted, y, p)
            if grown.bit_count() > p:
                if k:
                    for x in bits(grown & ~protected):
                        visit(protected, deleted | x, k-1)
                return
        results.add((deleted, protected))

    for group in combinations(bits(marks), 2*t+1):
        visit(sum(group), 0, t)
    return results


def check(adj, t, p, stats):
    n = len(adj)
    m = (3*n+n*n)*(t+1)+n
    limit = (3**(4*t+1)*(1+m+(t+1)*(2*n+1)*(m+1))
             + 2**(4*t+1)*(t+1)*(p+1)**t)
    counts = Counter()

    def build(region, boundary):
        assert boundary.bit_count() <= 4*t and not boundary & ~region
        if region.bit_count() <= 4*t+1:
            return 'tip', region
        counts['splits'] += 1
        marks = boundary | sum(islice(bits(region & ~boundary), 4*t+1-boundary.bit_count()))
        flow = first(adj, region, marks, t, counts)
        backup = second(adj, region, marks, t, p, counts)
        if not (flow or backup):
            return None
        counts['first' if flow else 'second'] += 1
        deleted, protected = min(flow or backup, key=lambda q: tuple(tuple(bits(x)) for x in q))
        active = region & ~deleted
        parts = [grow(adj, active, v, n) for v in bits(active)]
        root = marks | deleted
        children = []
        for d in reversed(list(dict.fromkeys(reversed(parts)))):
            if d & protected:
                assert d.bit_count() <= p
                children.append(('tip', d | deleted))
            else:
                assert d | deleted != region
                children.append(build(d | deleted, (d & marks) | deleted))
        if None in children:
            counts['propagated'] += 1
            return None
        tree = ('tip', root)
        for child in reversed(children):
            tree = ('fork', root, child, tree)
        assert names(tree) == region and not boundary & ~bag(tree)
        return tree

    tree = build(sum(adj), 0)
    promised = has_layout(adj, t, p)
    assert counts['splits'] <= n
    cost = sum(counts[key] for key in ('assignments', 'arcs', 'arc work', 'visits'))
    assert cost <= counts['splits'] * limit
    if tree is None:
        assert not promised
        stats['failures'] += 1
    else:
        assert names(tree) == sum(adj) and bag(tree).bit_count() <= 5*t+1
        assert linked(tree) and connected(tree) and covers(adj, tree) and sized(tree, t, p, 0)
        stats['promised' if promised else 'other successes'] += 1
    stats.update(counts)
    stats['cases'] += 1
    return tree


def main():
    stats = Counter()
    for n in range(6):
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            for p in range(1, max(n, 1)+1):
                check(adj, 0, p, stats)
    print('zero budget', dict(sorted(stats.items())))
    stats = Counter()
    edges = list(combinations(range(6), 2))
    for code in range(0, 1 << len(edges), 127):
        adj = adjacency(6, [e for i, e in enumerate(edges) if code >> i & 1])
        for p in (1, 3, 5):
            check(adj, 1, p, stats)
    for n in range(6, 11):
        for graph in ([(v, v+1) for v in range(n-1)],
                      [(v, n-1) for v in range(n-1)], list(combinations(range(n), 2)),
                      list(combinations(range(n-5, n), 2))):
            for p in (1, 4, n-1):
                check(adjacency(n, graph), 1, p, stats)
    assert all(stats[k] for k in ('failures', 'promised', 'other successes', 'first', 'second'))
    print('positive budget', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
