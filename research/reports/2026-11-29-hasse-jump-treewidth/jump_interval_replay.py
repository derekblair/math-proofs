"""Finite checks for thinning signed orders without dropping coordinates.

Use literal extensions on small orders. Compare actual count words from
two single-bag templates and the full binary cursors. Exercise separator
choice separately, including graphs whose two widths go in opposite
directions. The asymptotic statements and Lean remain UNVERIFIED.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_active_sign_replay import (
    MISSING, NEG, NEG_ZERO, POISON, POS, ZERO, closure, covers, feasible,
    subsets, value as gain, winners,
)
from jump_automatic_replay import realize
from jump_binary_index_replay import encode, scan, value
from jump_decomposition_replay import exact_width
from jump_prefix_template_replay import check_size, evaluate, specialize, template
from jump_probe_cost_replay import probe


def parts(vertices, edges):
    remaining = set(vertices)
    while remaining:
        group = {remaining.pop()}
        while True:
            reached = group | {b for a, b in edges if a in group} | {
                a for a, b in edges if b in group}
            if reached == group:
                break
            group = reached
        remaining.difference_update(group)
        yield frozenset(group)


def graph(edges):
    return edges | frozenset((j, i) for i, j in edges)


@cache
def width(n, relation):
    return exact_width(n, graph(covers(n, relation)))


@cache
def thin(n, relation, active):
    low = active | {b for a, b in relation if a in active}
    high = active | {a for a, b in relation if b in active}
    result = frozenset((a, b) for a, b in relation if a in low and b in high and
                       (a in active or b in active or any(
                           (a, c) in relation and (c, b) in relation for c in active)))
    assert closure(n, result) == result
    old, new = covers(n, relation), covers(n, result)
    assert all(a in active or b in active for a, b in new)
    comparable = {(a, b) for a, b in relation if a in active and b in active}
    assert old & comparable == new & comparable
    for a, b in comparable:
        for z in range(n):
            if (a, z) in relation and (z, b) in relation:
                assert (a, z) in result and (z, b) in result
    classes = set(parts(active, comparable))
    assert {p & active for p in parts(range(n), new) if p & active} == classes
    bound = max(map(len, classes), default=0)
    assert width(n, result) <= bound <= len(active)
    return result, bound


@cache
def side(n, relation):
    adj = graph(covers(n, relation))
    # For a fixed nonempty left side take all common neighbours.
    return max(min(len(left), sum(
        all((x, y) in adj for x in left) for y in range(n)))
        for left in subsets(range(n)))


def profile_checks(n, relation, active, stats):
    low = active | {b for a, b in relation if a in active}
    high = active | {a for a, b in relation if b in active}
    gen = {(a, b) for a, b in relation if a in low and b in high
           and (a in active or b in active)}
    result, _ = thin(n, relation, active)
    assert closure(n, gen) == result
    assert side(n, result) <= width(n, result)
    assert side(n, relation) <= width(n, relation)
    stats['profile instances'] += 1

    old, new = covers(n, relation), covers(n, result)
    colors = {}
    for inside in subsets(range(n)):
        outside = frozenset(range(n)) - inside

        def contacts(x, edges):
            return tuple(((x, z) in edges, (z, x) in edges) for z in sorted(outside))

        def profile(x, color, order):
            return (color[x], frozenset(color[y] for y in inside if (x, y) in order),
                    frozenset(color[y] for y in inside if (y, x) in order))

        # The coarsest possible directed outside twins on each cut.
        base = {x: contacts(x, old) for x in inside}
        first = {x: (profile(x, base, relation), x in active, x in low, x in high)
                 for x in inside}
        second = {x: profile(x, first, result) for x in inside}
        colors[inside] = (first, second)
        for x, y in combinations(inside, 2):
            if first[x] == first[y]:
                assert contacts(x, gen) == contacts(y, gen)
                stats['generator twins'] += 1
            if second[x] == second[y]:
                assert contacts(x, new) == contacts(y, new)
                stats['cover twins'] += 1
        # Single-vertex inclusions generate all nested cuts.
        for z in inside:
            child = inside - {z}
            for kids, parent in zip(colors[child], colors[inside]):
                assigned = {}
                for x in child:
                    assert assigned.setdefault(kids[x], parent[x]) == parent[x]
            stats['cut inclusions'] += 1
        stats['cuts'] += 1


def packet(n, relation, weights, stats):
    # These small inputs all fit in one bag at guess zero.
    assert n <= 6
    tree = (tuple(range(n)), tuple(sorted(covers(n, relation))), ())
    cells = tuple(product(range(n), repeat=2))
    data = template(tree, cells, {e: gain(weights[e]) for e in tree[1]}, stats)
    budget = check_size(n, tree, data, stats)

    @cache
    def ask(p):
        if len(p) > n*n:
            return ()
        total = evaluate(n, *specialize(data, p), budget, stats)
        return encode(total, n*n+1)

    return ask


def cursor(n, ask, mode, arg):
    p, lo = (), ()
    for _ in range(n*n):
        boundary, _ = scan(lo, ask(p+(False,)))
        take = scan(boundary, arg)[1] if mode else len(p) < len(arg) and arg[len(p)]
        if take:
            lo = boundary
        p += (take,)
    return p, lo


def compare_packets(n, r, t, w, v, best, stats):
    a, b = packet(n, r, w, stats), packet(n, t, v, stats)
    cells = tuple(product(range(n), repeat=2))
    m = len(cells)
    bits = lambda s: tuple(e in s for e in cells)
    ordered = sorted(best, key=bits)
    words = list(map(bits, ordered))
    counts = Counter(z[:i] for z in words for i in range(m+1))
    queries = set(counts)
    if n <= 3:
        queries.update(z for j in range(m+1) for z in product((False, True), repeat=j))
    queries.update(z+(k,) for z in counts for k in (True, False))
    for p in queries:
        assert a(p) == b(p) == (encode(counts[p], m+1) if len(p) <= m else ())
    stats['prefix queries'] += len(queries)
    for i, z in enumerate(words):
        ranked = cursor(n, b, False, z)
        assert ranked == cursor(n, a, False, z)
        assert ranked[0] == z and value(ranked[1]) == i
        for arg in (ranked[1], encode(i, 79), encode(i)):
            assert cursor(n, a, True, arg) == cursor(n, b, True, arg) == ranked
        out = realize(n, r, set(covers(n, r)), set(ordered[i]))
        assert sorted(out) == list(range(n))
        assert all(out.index(x) < out.index(y) for x, y in r)
        assert ordered[i] <= set(zip(out, out[1:]))
        stats['valid round trips'] += 1
    for arg in (encode(len(best)), encode(len(best)+51, 77)):
        assert scan(a(()), arg)[1] and scan(b(()), arg)[1]
        assert cursor(n, a, True, arg) == cursor(n, b, True, arg)
        stats['invalid indices'] += 1
    for z in [words[0][:-1], words[-1]+(False,), (True,)*m]:
        assert cursor(n, a, False, z) == cursor(n, b, False, z)
        if n or z:
            assert len(z) != m or value(b(z)) == 0
            stats['bad matrices'] += 1


def compare(n, relation, weights, stats, packets=False):
    old = covers(n, relation)
    usable = {e for e in old if gain(weights[e]) >= 0}
    active = frozenset(z for e in usable for z in e)
    thinned, cluster = thin(n, relation, active)
    new = covers(n, thinned)
    masked = {e: weights[e] if e in old else MISSING for e in new}
    assert {e for e in new if gain(masked[e]) >= 0} == usable
    original, reduced = feasible(n, relation), feasible(n, thinned)
    legal = {s for s in original if s <= usable}
    assert legal == {s for s in reduced if s <= usable}
    best, winning = winners(original, weights)
    assert (best, winning) == winners(reduced, masked)
    stats['instances'] += 1
    stats['winners'] += len(winning)
    stats['legal subsets'] += len(legal)
    stats['changed orders'] += thinned != relation
    stats['new covers'] += len(new-old)
    stats['smaller width'] += width(n, thinned) < width(n, relation)
    stats['several active classes'] += cluster < len(active)
    stats['signed zero'] += NEG_ZERO in weights.values()
    if packets:
        compare_packets(n, relation, thinned, weights, masked, winning, stats)
    return best, thinned


def race(n, relation, active, stats):
    altered, size = thin(n, relation, active)
    graphs = [graph(covers(n, r)) for r in (relation, altered)]
    widths = [width(n, r) for r in (relation, altered)]
    guesses = [next(i for i in range(n+1) if probe(n, g, i)[0]) for g in graphs]
    t = 0
    for _ in range(n):
        hits = [probe(n, g, t)[0] for g in graphs]
        t += not any(hits)
    assert t == min(guesses) <= min(widths)
    choice = int(not probe(n, graphs[0], t)[0])
    assert guesses[choice] == t and widths[choice] <= 5*(min(widths)+1)
    assert choice == int(guesses[1] < guesses[0])
    stats['races'] += 1
    stats['thinned first'] += choice
    stats['original first'] += guesses[0] < guesses[1]
    stats['ties'] += guesses[0] == guesses[1]
    return widths, size


def controls(stats):
    # An alternative path contains two inactive vertices. Keeping its
    # endpoints only, or retaining arbitrary noncover weights, breaks it.
    n = 5
    arcs = [(0, 1), (1, 4), (0, 2), (2, 3), (3, 4)]
    relation = closure(n, arcs)
    weights = {e: POS if e in arcs[:2] else NEG if e in arcs else POISON
               for e in product(range(n), repeat=2)}
    score, altered = compare(n, relation, weights, stats, True)
    assert score == 2 and (2, 3) not in altered
    assert {(0, 3), (2, 4)} <= covers(n, altered)
    assert winners(feasible(n, altered), weights)[0] > score

    # An inactive common lower vertex must not tie the pairs together.
    n = 9
    relation = closure(n, [(0, j) for j in range(1, 5)]+[(j+4, j) for j in range(1, 5)])
    assert race(n, relation, frozenset(range(1, n)), stats) == ([1, 1], 2)
    # A dense negative block feeds a matching via one inactive endpoint.
    n = 10
    relation = closure(n, [*product(range(3), range(3, 7)), (0, 8), (7, 8), (9, 6)])
    # Vertex 6 belongs to just one active pair although many inactive
    # vertices lie below it.
    assert race(n, relation, frozenset([6, 7, 8, 9]), stats) == ([3, 1], 2)
    # Thinning a tree can create a complete rectangle. Number its two
    # sides first, so the initial separator test notices the obstruction.
    n = 11
    relation = closure(n, [(i+6, i) for i in range(3)] + [(i, 3) for i in range(3)] +
                       [(3, 4), (4, 5), (5, 9), (9, 10)])
    widths, size = race(n, relation, frozenset((0, 1, 2, 6, 7, 8, 9, 10)), stats)
    assert widths == [1, 3] and size == 8
    assert side(n, relation) == 1
    assert side(n, thin(n, relation, frozenset((0, 1, 2, 6, 7, 8, 9, 10)))[0]) == 3
    assert stats['thinned first'] and stats['original first'] and stats['ties']

    # A connected height-two example. Only an alternating path is
    # active. Its size and the original rectangle side can grow together
    # while the new side remains one.
    for r in range(2, 5):
        n = 3*r
        active = frozenset(range(2*r, n))
        path = [(j, j+1) if j % 2 == 0 else (j+1, j) for j in range(2*r, n-1)]
        relation = closure(n, [*product(range(r), range(r, 2*r)), (0, 2*r+1), *path])
        result, size = thin(n, relation, active)
        assert len(list(parts(range(n), relation))) == 1
        assert result == frozenset(path)
        assert side(n, relation) == size == r
        assert side(n, result) == width(n, result) == 1
        stats['rectangle and path'] += 1

    for k in range(257):
        limit = (k+2)**(73*(k+1))
        assert k <= limit and 3**(4*(k+1)+1) <= limit
        assert (5*(k+1)+2)**(73*(5*(k+1)+1)) <= limit**24
        stats['power tests'] += 1


def main():
    if not __debug__:
        raise RuntimeError('Replay requires assertions')
    stats = Counter()
    for n in range(6):
        orders = {closure(n, arcs) for arcs in subsets(tuple(combinations(range(n), 2)))}
        for r in sorted(orders, key=sorted):
            edges = sorted(covers(n, r))
            stats['natural orders'] += 1
            for active in {frozenset(x for e in picked for x in e) for picked in subsets(edges)}:
                profile_checks(n, r, active, stats)
            for words in product((NEG, NEG_ZERO, ZERO, POS), repeat=len(edges)):
                compare(n, r, dict(zip(edges, words)), stats,
                        n <= 3 or (n == 4 and all(t in (NEG, NEG_ZERO) for t in words)))
    controls(stats)
    print('interval thinning', dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
