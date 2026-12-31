"""Exhaust the strict clique splits of two starting envelopes.

Use the complete relation and one optimum elimination fill. Vertices
and unordered edges have separate bit masks. All envelopes implicitly
include every diagonal entry. The input graphs have no loops.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations

from jump_width_completion_replay import exact_width, extract, measure
from jump_width_detour_replay import candidate, residual
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def optimum_fill(adj, width):
    """Keep the union of the bags consisting of a vertex and its later neighbours."""
    for order in permutations(adj):
        live = sum(adj)
        rows = adj.copy()
        for v in order:
            live ^= v
            later = rows[v] & live
            if later.bit_count() > width:
                break
            for u in bits(later):
                rows[u] |= later ^ u
        else:
            return rows
    raise AssertionError('no optimum order')


def separations(vertices, pairs):
    """Every nonconstant Boolean coloring off S, up to exchange of colors."""
    for sep in range(vertices+1):
        outside = vertices ^ sep
        for left in subsets(outside, outside & -outside):
            right = outside ^ left
            if right:
                crossing = sum(1 << i for i, (x, y) in enumerate(pairs)
                               if (x & left and y & right) or (y & left and x & right))
                yield sep, crossing


def replay(n, stats):
    vertices = (1 << n)-1
    edges = list(combinations(range(n), 2))
    pairs = [(1 << x, 1 << y) for x, y in edges]
    complete = (1 << len(edges))-1
    cuts = list(separations(vertices, pairs))
    graphs = [frozenset(e for i, e in enumerate(edges) if g >> i & 1)
              for g in range(complete+1)]
    rows = [adjacency(n, graph) for graph in graphs]

    @cache
    def envelope(h):
        """Check every connected region and every clique touching it, including overlaps."""
        adj = rows[h]
        common = {}
        for b in range(vertices+1):
            fit = vertices
            for y in bits(b):
                fit &= adj[y] | y
            if not b & ~fit:
                common[b] = fit
        maximal = [b for b, fit in common.items() if b == fit]
        for region in range(1, vertices+1):
            if next(components(adj, region)) != region:
                continue
            touch = region | neighbourhood(adj, region)
            for b, fit in common.items():
                if not b & ~touch:
                    assert fit & region, (n, h, region, b)
                    stats['pivot tests'] += 1
        stats['distinct envelopes'] += 1
        return common, maximal, max(b.bit_count() for b in maximal)

    def check_stable(g, h, width, common, maximal, bound):
        for b in common:
            assert any(not b & ~m for m in maximal)
            for x, y in combinations(bits(b), 2):
                live = (vertices ^ b) | x | y
                assert residual(rows[g], live, x, y) is not None
                stats['clique links'] += 1
        assert all(candidate(rows[g], vertices, b) for b in maximal)
        stats['maximal cliques'] += len(maximal)
        tape = extract(range(n), graphs[g], graphs[h])
        assert all(sum(1 << x for x in row) in common for _, row in tape)
        actual = measure(n, graphs[g], tape)
        assert width <= actual <= max(0, bound-1)
        stats['stable tapes'] += 1
        stats['optimal tapes'] += actual == width
        stats['rows rebuilt'] += len(tape)

    for g, graph in enumerate(graphs):
        width = exact_width(n, graph)
        fill = optimum_fill(rows[g], width)
        optimum = sum(1 << i for i, (x, y) in enumerate(pairs) if fill[x] & y)
        assert fill == rows[optimum] and envelope(optimum)[2] <= width+1
        legal = [(s, cross) for s, cross in cuts if not g & cross]
        seen, stable = set(), set()
        # Visit the optimum fill first, exhausting all its descendants
        # before starting the larger search. Merge equal relations.
        for start in (optimum, complete):
            pending = [start]
            while pending:
                h = pending.pop()
                if h in seen:
                    continue
                seen.add(h)
                assert not g & ~h
                common, maximal, bound = envelope(h)
                changed = False
                for sep, cross in legal:
                    if sep in common and h & cross:
                        child = h & ~cross
                        assert child < h and envelope(child)[2] <= bound
                        pending.append(child)
                        changed = True
                        stats['strict splits'] += 1
                if not changed:
                    stable.add(h)
                    check_stable(g, h, width, common, maximal, bound)
            assert stable
        stats['graphs'] += 1
        stats['relations visited'] += len(seen)
        stats['multiple stable outcomes'] += len(stable) > 1
        stats['optimum fill split'] += optimum not in stable
    envelope.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    totals = Counter()
    for size in range(6):
        replay(size, totals)
    assert totals['graphs'] == 1100
    assert totals['multiple stable outcomes'] and totals['optimum fill split']
    print('all graphs through five, all strict splits', dict(sorted(totals.items())))
