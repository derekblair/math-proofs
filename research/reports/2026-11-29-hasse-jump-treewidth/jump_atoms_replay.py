"""Cross-check the clique-cut search against exact elimination.

Coalesce equal seed supports and equal rows for the larger cases.
For small orders also test the numerical address format and every
synchronous round of the literal ordered product.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_blocks_replay import literal
from jump_decomposition_replay import cases, exact_width
from jump_district_replay import shrink
from jump_pairs_replay import omitted
from jump_slices_replay import words
from jump_solution_replay import reference


def subsets(xs, limit=None):
    for n in range(1 + (len(xs) if limit is None else min(len(xs), limit))):
        yield from map(frozenset, combinations(xs, n))


def test(n, edges, stats):
    verts = frozenset(range(n))
    graph = set(edges) | {(v, u) for u, v in edges}
    adj = [{y for x, y in graph if x == v} for v in verts]
    opt = exact_width(n, graph)
    stats['orders'] += 1

    @cache
    def labels(cut):
        h = list(range(n))
        for x, y in edges:
            if x not in cut and y not in cut:
                a, b = h[x], h[y]
                h = [max(a, b) if z in (a, b) else z for z in h]
        return h

    cuts = [c for c in subsets(verts, 2) if all(e in graph for e in combinations(c, 2))]
    same = {frozenset((x, y)) for x, y in combinations(verts, 2)
            if all(x in c or y in c or labels(c)[x] == labels(c)[y] for c in cuts)}

    def together(b):
        return all(frozenset(pair) in same for pair in combinations(b, 2))

    def region(s):
        return frozenset(x for x in verts if all(
            x in c or (s-c and all(labels(c)[x] == labels(c)[a] for a in s-c))
            for c in cuts))

    regions = {s: region(s) for s in subsets(verts, 3)}
    assert all(together(r) for r in regions.values())
    local = [b for b in subsets(verts) if together(b)]
    for b in local:
        assert b <= regions[frozenset(sorted(b)[:3])]
    stats['regions'] += len(regions)
    stats['boundaries'] += len(local)
    removed = [omitted(adj, k) for k in range(n+1)]
    pop = [max(len(r - rem) for r in regions.values()) for rem in removed]
    assert pop == sorted(pop) and opt <= pop[opt]
    assert pop[opt] == max(len(b - removed[opt]) for b in local)
    stats['strict local savings'] += pop[opt] < max((
        sum(labels(frozenset())[v] == i and v not in removed[opt] for v in verts)
        for i in verts), default=0)
    stats['strict scan savings'] += pop[opt] < pop[-1]

    @cache
    def component(d):
        return bool(d) and len({labels(verts-d)[x] for x in d}) == 1

    @cache
    def outside(d):
        return frozenset().union(*(adj[x] for x in d)) - d

    # Check every minimum connector, independently of the forest.
    for d in subsets(verts):
        if not component(d):
            continue
        e = outside(d)
        if not together(e):
            continue
        best = len(d)
        for t in subsets(d):
            if len(t) > best:
                break
            if component(t) and e <= outside(t):
                best = len(t)
                assert all(together(e | {z}) for z in t)
                stats['connectors'] += 1
                stats['proper connectors'] += t != d


    def address(b, h, i, j):
        return frozenset(x for x in verts-b-h
                         if (i == n or labels(h)[x] == i) and j <= labels(b)[x])

    for k in range(opt+1):
        leaves = removed[k]
        cores = {s: r-leaves for s, r in regions.items()}
        # Multiplicity of a fixed support in all lists of lengths 0..3.
        multiplicity = (1, 3, 8, 6)
        total = sum(multiplicity[len(s)] * (n+1) *
                    sum((len(a)+1)**j for j in range(k+2)) for s, a in cores.items())
        size = (total * (n+1))**2
        assert (pop[k]+2)**(k+1) <= size
        stats['panels'] += 1

        @cache
        def search(u, b):
            if len(b) > k+1 or len(b & leaves) > 1 or not together(b):
                return ()
            assert any(b - leaves <= core for core in cores.values())
            row = tuple(sorted(b))
            if not u:
                return ((True, row),)
            i = min(labels(b)[x] for x in u)
            d = frozenset(x for x in verts-b if labels(b)[x] == i)
            assert d <= u
            right = search(u-d, b)
            if not right:
                return ()
            for z in sorted(d):
                a = outside(d) | {z}
                assert a <= b | {z} and address(a, b, i, 0) == d-{z}
                left = search(d-{z}, a)
                if left:
                    if not together(a | b):
                        stats['crossings'] += 1
                    return left + right + ((False, row),)
            return ()

        tape = search(verts, frozenset())
        assert bool(tape) == (k == opt)
        if tape:
            assert len(tape) == 2*n+1 and reference(n, edges, tape) == opt
        stats['states'] += search.cache_info().misses
        search.cache_clear()
        if n <= 2:
            options = []
            for seed, extra in product(words(n, 3), range(n+1)):
                letters = (extra,) + tuple(sorted(cores[frozenset(seed)]))
                options.extend(tuple(letters[i] for i in w) for w in words(len(letters), k+1))
            assert len(options) == total
            assert all(tuple(sorted(b)) in options for b in local
                       if len(b) <= k+1 and len(b & leaves) <= 1)
            stats['words'] += len(options)
            if n <= 1:
                bank = [(tuple(sorted(address(frozenset(b), frozenset(h), i, j))), b)
                        for b, h, i, j in product(options, options, range(n+1), range(n+1))]
                assert len(bank) == size
                old = []
                for _ in range(n+1):
                    old = list(literal(n, edges, k, bank, old))
                    stats['literal rounds'] += 1
                assert any(len(t) == 2*n+1 and reference(n, edges, t) == opt for t in old)


    for t in range(opt+1):
        limit = 5*(t+1)
        if limit < opt:
            continue
        values = [pop[min(k, n)] + 2 for k in range(limit+1)]
        need = values[opt]**(opt+1)
        for d in (0, 1, 2):
            budget = ((limit+6)**(2*limit+8) + n+1)**d
            passed = [k for k, a in enumerate(values) if shrink(budget, a, k+1)]
            assert passed == [k for k, a in enumerate(values) if a**(k+1) <= budget]
            cutoff = max(passed, default=0)
            assert values[cutoff]**(cutoff+1) <= budget + values[0]
            assert (opt <= cutoff) == (opt == 0 or need <= budget)
            stats['guards'] += 1
    for f in (outside, component, labels):
        f.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for count, arcs in cases():
        if count > 7:
            break
        test(count, arcs, totals)
    # Two K3,3 subgraphs meeting in a single edge.
    glued = set(product((0, 1, 2), (3, 4, 5))) | set(product((0, 6, 7), (3, 8, 9)))
    test(10, tuple(sorted(glued)), totals)
    assert all(totals[k] for k in ('proper connectors', 'strict local savings',
                                   'crossings', 'strict scan savings'))
    print('clique cuts', dict(sorted(totals.items())))
