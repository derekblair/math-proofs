"""Test local incident covers, both power comparisons and the witness construction.

Use all subsets to minimize covers independently of the retained
alphabet. Reconstruct a bag tape with the local contact rule and
check it independently of the optimization and the width bound.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_atoms_replay import subsets
from jump_decomposition_replay import cases, exact_width
from jump_pairs_replay import omitted
from jump_solution_replay import reference


def test(n, edges, stats):
    verts = frozenset(range(n))
    graph = set(edges) | {(v, u) for u, v in edges}
    adj = [frozenset(y for x, y in graph if x == i) for i in range(n)]
    sets = list(subsets(verts))
    cuts = [b for b in subsets(verts, 2) if all(e in graph for e in combinations(b, 2))]

    @cache
    def reach(start, blocked):
        assert start not in blocked
        seen, todo = {start}, [start]
        while todo:
            v = todo.pop()
            pending = adj[v] - blocked - seen
            todo.extend(pending)
            seen.update(pending)
        return frozenset(seen)

    compatible = {x: frozenset(y for y in verts if all(
        y in c or y in reach(x, c) for c in cuts if x not in c)) for x in verts}

    def together(b):
        return all(b <= compatible[x] for x in b)

    def live(b):
        return all(b - c for c in cuts)

    def hull(b):
        assert live(b)
        return frozenset(x for x in verts if b <= compatible[x])

    def covers(b, c):
        return all(adj[x] <= c for x in b - c)

    @cache
    def least(b):
        return next(c for c in sets if covers(b, c))

    regions = [b for b in sets if together(b)]
    q = max(len(least(b)) for b in regions)
    w = exact_width(n, graph)
    per_component = max((len(least(reach(x, frozenset()))) for x in verts), default=0)
    assert w <= q <= per_component <= n
    stats['orders'] += 1
    stats['inseparable sets'] += len(regions)
    stats['below component cover'] += q < per_component
    stats['above width'] += w < q
    for b in regions:
        if live(b):
            assert together(hull(b))
            assert b <= hull(b)
            assert len(least(hull(b))) <= q
        else:
            assert len(b - least(b)) <= 1
        stats['external endpoints'] += bool(least(b) - b)
    for k in range(n + 1):
        lost = omitted(adj, k)
        a = max(len(b - lost) for b in regions)
        assert a <= q + k*q*q
        if k >= max(2, w):
            assert q <= max(2, a)
            for b in regions:
                if len(b) <= 2:
                    continue
                c = (b | frozenset().union(*(adj[x] for x in b & lost))) - lost
                assert covers(b, c) and together(c) and len(c) <= a
                stats['neighbor covers'] += 1
        if k == w:
            p, d = (q+2)**(w+1), (a+2)**(w+1)
            assert a+2 <= (q+2)**3 and d <= p**3 and p <= d+(n+2)**2
            if w >= 2:
                assert q <= a
            stats['strict lower'] += w >= 2 and q < a
        stats['cutoffs'] += 1

    def tape(s, b, c):
        assert together(b) and len(b - c) <= 1 and len(c) <= q
        assert covers(hull(b) if live(b) else b, c)
        row = tuple(sorted(b))
        if not s:
            return ((True, row),)
        d = reach(min(s), b)
        assert d <= s
        e = frozenset().union(*(adj[x] for x in d)) - d
        assert e <= b
        t = next(t for t in subsets(d)
                 if t and reach(min(t), verts - t) == t and all(adj[x] & t for x in e))
        u = t | e
        assert together(u)
        if live(e):
            new = c
            stats['inherited'] += 1
        else:
            new = least(hull(u) if live(u) else u)
            stats['fresh'] += 1
        assert covers(u, new) and len(e - new) <= 1
        if e - new:
            z = min(t & adj[min(e - new)])
            assert z in new
            stats['forced contact'] += 1
        else:
            z = min(t)
        return tape(d - {z}, e | {z}, new) + tape(s - d, b, c) + ((False, row),)

    proof = tape(verts, frozenset(), frozenset())
    assert len(proof) == 2*n + 1
    assert w <= reference(n, edges, proof) <= q
    stats['tape records'] += len(proof)
    least.cache_clear()
    reach.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for count, arcs in cases():
        if count <= 8:
            test(count, arcs, totals)
    glued = set(product((0, 1, 2), (3, 4, 5))) | set(product((0, 6, 7), (3, 8, 9)))
    test(10, tuple(sorted(glued)), totals)
    assert all(totals[k] for k in ('inherited', 'fresh', 'forced contact', 'external endpoints',
                                   'below component cover', 'above width', 'strict lower'))
    print('incident covers', dict(sorted(totals.items())))
