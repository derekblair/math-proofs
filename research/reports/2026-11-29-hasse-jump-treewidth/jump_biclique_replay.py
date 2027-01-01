"""Check the small-colour and external-neighbour bags of undirected terms.

Use the resulting bags as a schedule for the finite signed separator replay.
Its prefix totals and binary walks are compared with subsets of actual bumps.
This tests the structural argument and a possible schedule. The automatic
machine chooses its own schedule from the order. Lean is UNVERIFIED.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_automatic_replay import closure, realize
from jump_binary_index_replay import encode, scan, value, walk
from jump_decomposition_replay import exact_width
from jump_prefix_template_replay import check_size, evaluate, specialize, template
from jump_prefix_replay import extensions
from jump_prefix_template_replay import check as signed_check
from jump_rank_tables_replay import pair
from jump_required_subsets_signed_replay import cover_reduction


def natural(n, covers):
    """Join halves, then merge vertices with equal future contacts."""
    graph = set(covers) | {(v, u) for u, v in covers}

    def build(vertices):
        if not vertices:
            return ('empty',), {}
        if len(vertices) == 1:
            x, = vertices
            return ('leaf', x, x), {x: x}
        cut = len(vertices) // 2
        a, left = build(vertices[:cut])
        b, right = build(vertices[cut:])
        term = ('fork', a, b)
        rectangles = {(left[x], right[y]) for x, y in graph if x in left and y in right}
        for i, j in sorted(rectangles):
            term = ('link', i, j, term)
        labels = left | right
        future = {}
        for i in sorted(set(labels.values())):
            contacts = frozenset(y for x, y in graph if x == i and y not in labels)
            j = future.setdefault(contacts, i)
            if i != j:
                term = ('paint', i, j, term)
                labels = {x: (j if c == i else c) for x, c in labels.items()}
        return term, labels

    return build(tuple(range(n)))[0]


def interpret(term, k):
    """Save the colouring at every occurrence, including repeated links."""
    nodes, graph = [], set()

    def visit(t):
        match t:
            case ('empty',):
                labels, children = {}, ()
            case ('leaf', x, i):
                labels, children = {x: i}, ()
            case ('fork', a, b):
                l, r = visit(a), visit(b)
                left, right = nodes[l][0], nodes[r][0]
                assert left.keys().isdisjoint(right)
                labels, children = left | right, (l, r)
            case (op, i, j, a):
                assert 0 <= i < k and 0 <= j < k
                child = visit(a)
                labels, children = nodes[child][0], (child,)
                if op == 'paint':
                    labels = {x: j if c == i else c for x, c in labels.items()}
                else:
                    assert op == 'link' and i != j
                    graph.update((x, y) for x, c in labels.items() for y, e in labels.items()
                                 if (c, e) in ((i, j), (j, i)))
            case _:
                raise ValueError(t)
        assert all(0 <= c < k for c in labels.values())
        nodes.append((labels, children))
        return len(nodes) - 1

    visit(term)
    adj = {x: {y for u, y in graph if x == u} for x in nodes[-1][0]}
    return nodes, adj


def contains(adj, side):
    """In a loopless graph the common neighbours exclude every chosen name."""
    return any(len(set.intersection(*(adj[x] for x in left))) >= side
               for left in combinations(adj, side))


def cut(labels, adj, d):
    mult = Counter(labels.values())
    interior = {x for x, i in labels.items() if mult[i] > d}
    outside = set().union(*(adj[x] for x in interior)) - labels.keys()
    return interior, (labels.keys() - interior) | outside


def bags(nodes, adj, k, d, stats):
    assert d >= 1 and not contains(adj, d + 1)
    regions, seen, together = [], Counter(), Counter()
    covered = set()
    for labels, children in nodes:
        interior, boundary = cut(labels, adj, d)
        assert len(boundary) <= k*d
        for x, y in combinations(labels, 2):
            if labels[x] == labels[y]:
                assert adj[x] - labels.keys() == adj[y] - labels.keys()
        if len(children) == 2:
            a, b = (regions[c][0] for c in children)
            assert all(adj[x].isdisjoint(b) for x in a)
            stats['forks with both interiors'] += bool(a and b)
        promoted = interior - set().union(*(regions[c][0] for c in children))
        bag = boundary | promoted
        assert bag == boundary.union(*(regions[c][1] for c in children))
        assert len(bag) <= 3*k*d
        for c in children:
            old, margin, root = regions[c]
            assert old <= interior and margin <= bag
            together.update(root & bag)
        seen.update(bag)
        covered.update((x, y) for x in bag for y in adj[x] & bag)
        regions.append((interior, boundary, bag))
        stats['cuts'] += 1
        stats['external cuts'] += bool(boundary - labels.keys())
        stats['promotion cuts'] += bool(promoted)
        stats['max bag'] = max(stats['max bag'], len(bag))

    # A nonempty induced subforest is connected iff it has one fewer edge.
    assert set(seen) == set(adj)
    assert all(seen[x] == together[x] + 1 for x in seen)
    assert covered == {(x, y) for x in adj for y in adj[x]}
    stats['decompositions'] += 1
    return regions


def schedule(nodes, regions, covers):
    """Route to the highest containing bag. Attach children to its copied tip."""
    def visit(i, edges):
        _, _, root = regions[i]
        bag = tuple(sorted(root))
        local = tuple(e for e in edges if set(e) <= root)
        result = (bag, local, ())
        pending = set(edges) - set(local)
        for c in nodes[i][1]:
            core, boundary, _ = regions[c]
            if not core:
                continue
            sub = tuple(e for e in edges if set(e) & core)
            assert set(sub) <= pending and all(set(e) <= core | boundary for e in sub)
            pending.difference_update(sub)
            child = visit(c, sub)
            result = (bag, tuple(sorted(result[1] + sub)), (result, child))
        assert not pending and result[1] == edges
        return result

    return visit(len(nodes)-1, covers)


def batch(n, tree, pairs, weights, choices, stats):
    """One packet, including invalid matrices, prefixes and binary indices."""
    internal = Counter()
    data = template(tree, pairs, weights, internal)
    budget = check_size(n, tree, data, internal)
    scores = {s: sum(weights[e] for e in s) for s in choices}
    best = max(scores.values())
    winners = sorted(tuple(e in s for e in pairs) for s in choices if scores[s] == best)
    m = len(pairs)

    @cache
    def ask(p):
        if len(p) > m:
            return 0
        return evaluate(n, *specialize(data, p), budget, internal)

    def rank(z):
        if len(z) != m or scan(encode(ask(z)), ())[1]:
            return None
        return walk(m, ask, z, True, True, internal)[1]

    def seek(i):
        if scan(encode(ask(())), i)[1]:
            return None
        z, _ = walk(m, ask, i, False, True, internal)
        selected = {e for e, b in zip(pairs, z) if b}
        u = realize(n, closure(n, weights), set(weights), selected)
        assert sorted(u) == list(range(n))
        assert all(u.index(x) < u.index(y) for x, y in weights)
        assert selected <= set(zip(u, u[1:]))
        return z

    assert ask(()) == len(winners) and ask(winners[0]+(False,)) == 0
    tests = list(product((False, True), repeat=m)) + [winners[0]+(False,)]
    if m:
        tests.append(winners[0][:-1])
    for z in tests:
        r = rank(z)
        assert r == (winners.index(z) if z in winners else None)
        stats['matrix tests'] += 1
        stats['matrix rejections'] += r is None
    for i in range(len(winners)+1):
        for arg in (encode(i), encode(i, 72)):
            z = seek(arg)
            assert z == (winners[i] if i < len(winners) else None)
            if z is not None:
                assert rank(z) == value(arg)
            stats['seek tests'] += 1
            stats['seek rejections'] += z is None
    assert internal['templates'] == 1
    stats['mixed batches'] += 1


def signed(n, covers, tree, stats, cursor):
    choices = {frozenset(e for e, b in zip(covers, bits) if b)
               for bumps in extensions(n, covers)
               for bits in product(*((False, True) if b else (False,) for b in bumps))}
    pairs = tuple(product(range(n), repeat=2))
    m = len(covers)
    for values in ([0]*m, [1]*m, [-1]*m, [(2**103+1, -2**101, 0)[i % 3] for i in range(m)]):
        weights = dict(zip(covers, values))
        signed_check(n, tree, pairs, weights, choices, stats, cursor)
        if n <= 3:
            batch(n, tree, pairs, weights, choices, stats)
    pair.cache_clear()
    stats['signed orders'] += 1


def orders(stats, cursor):
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        orders = {cover_reduction(n, [e for e, b in zip(pairs, mask) if b])
                  for mask in product((False, True), repeat=len(pairs))}
        for covers in sorted(orders):
            k = max(n, 1)
            nodes, adj = interpret(natural(n, covers), k)
            assert set(adj) == set(range(n))
            assert {(x, y) for x in adj for y in adj[x] if x < y} == set(covers)
            side = next(i for i in range(n+1) if not contains(adj, i+1))
            d = max(1, side)
            width = exact_width(n, {(x, y) for x in adj for y in adj[x]})
            assert side <= width <= 3*k*d-1
            stats['width equal to side'] += width == side
            regions = bags(nodes, adj, k, d, stats)
            tree = schedule(nodes, regions, covers)
            if n <= 4 or max(len(r[2]) for r in regions) <= 3:
                signed(n, covers, tree, stats, cursor)
            stats['orders'] += 1


def block(vertices, colour):
    term = ('empty',)
    for x in vertices:
        term = ('fork', term, ('leaf', x, colour))
    return term


def bipartite(m, n):
    split = ('fork', block(range(m), 0), block(range(m, m+n), 1))
    return ('link', 1, 0, ('link', 0, 1, split))


def path(n):
    term = ('leaf', 0, 0)
    for x in range(1, n):
        term = ('fork', term, ('leaf', x, 1))
        term = ('paint', 1, 0, ('paint', 0, 2, ('link', 0, 1, term)))
    return term


def controls(stats):
    for n in (2, 4, 9, 32, 96):
        for term, k in ((bipartite(n, 1), 2), (path(n+1), 3)):
            nodes, adj = interpret(term, k)
            assert sum(map(len, adj.values())) == 2*n
            assert max(map(len, adj.values())) == (n if k == 2 else 2)
            bags(nodes, adj, k, 1, stats)
            stats['tree controls'] += 1
    for d in range(1, 5):
        # Both interiors in the indicated fork can be large on nonadjacent arms.
        term = ('fork', block(range(d+1), 0), block(range(d+1, 2*d+2), 0))
        nodes, adj = interpret(term, 1)
        bags(nodes, adj, 1, d, stats)

        # Relaxing the threshold by one allows crossing interiors. A long
        # opposite side can even break the k*d bound on the left boundary.
        nodes, adj = interpret(bipartite(d+1, 2*d+1), 2)
        assert contains(adj, d+1)
        left, right = nodes[-3][1]
        a, boundary = cut(nodes[left][0], adj, d)
        b, _ = cut(nodes[right][0], adj, d)
        assert len(boundary) > 2*d and any(adj[x] & b for x in a)
        bags(nodes, adj, 2, d+1, stats)
        stats['failed threshold controls'] += 1


def main():
    stats, cursor = Counter(), Counter()
    orders(stats, cursor)
    controls(stats)
    assert stats['orders'] == 408 and stats['templates'] == 4*stats['signed orders']
    assert stats['external cuts'] and stats['forks with both interiors']
    assert cursor['positive ties'] and cursor['zero answers']
    print('biclique', dict(sorted(stats.items())))
    print('cursor', dict(sorted(cursor.items())))


if __name__ == '__main__':
    main()
