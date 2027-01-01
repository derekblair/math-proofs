"""Greedy leaf and twin deletion on induced subgraphs of the original covers.

Compare with an independent check on every nonempty vertex subset for
small orders. Execute the rebuilt tapes after each insertion on those
inputs and at the end on larger shuffled half-graphs.
"""

from collections import Counter
from itertools import permutations
from random import Random

from jump_assembly_replay import target
from jump_expression_search_replay import interpret, subsets
from jump_profiles_replay import covers, orders, rename
from jump_two_replay import read


def hereditary(n, graph, stats):
    """Count distinct pairs of induced rows, without choosing a deletion."""
    outgoing = [{y for x, y in graph if x == v} for v in range(n)]
    incoming = [{x for x, y in graph if y == v} for v in range(n)]
    ok = True
    for names in subsets(range(n)):
        if not names:
            continue
        rows = {(names & outgoing[v], names & incoming[v]) for v in names}
        if len(rows) == len(names) and min(len(a | b) for a, b in rows) >= 2:
            ok = False
            stats['stuck subsets'] += 1
        stats['nonempty subsets'] += 1
    return ok


def peel(n, graph):
    out = [0]*n
    inc = [0]*n
    for u, v in graph:
        out[u] |= 1 << v
        inc[v] |= 1 << u
    live = (1 << n)-1
    removed = []
    while live:
        rows = {v: (out[v] & live, inc[v] & live) for v in range(n) if live >> v & 1}
        mult = Counter(rows.values())
        for v, (a, b) in rows.items():
            if (a | b).bit_count() <= 1 or mult[a, b] > 1:
                removed.append(v)
                live ^= 1 << v
                break
        else:
            return removed, list(rows)
    return removed, []


def restore(n, edges, directed, removed, stats):
    graph = target(edges, directed)
    tape = [(0, 0, 0)]
    live = []
    pendants = 0
    for v in reversed(removed):
        names = [v] + live
        # Check both arcs to each name, including the two possible twins.
        def matches(u):
            return all(((v, w) in graph) == ((u, w) in graph) and
                       ((w, v) in graph) == ((w, u) in graph) for w in names)

        twins = [u for u in live if matches(u)]
        adjacent = [u for u in live if (u, v) in edges or (v, u) in edges]
        leaf = (1, 1, v)
        if twins:
            u = twins[0]
            assert u not in adjacent
            at = tape.index((1, 1, u))
            tape[at+1:at+1] = [leaf, (2, 0, 0)]
            stats['twin'] += 1
            stats['twin over degree at most one'] += len(adjacent) <= 1
            stats['multiple twins'] += len(twins) > 1
        elif adjacent:
            u, = adjacent
            at = tape.index((1, 1, u))
            link = (4, 1, 2) if (u, v) in edges else (4, 2, 1)
            tape[at+1:at+1] = [leaf, (3, 1, 2), (2, 0, 0), link, (3, 2, 0)]
            pendants += 1
            stats['pendant'] += 1
        else:
            tape.extend([leaf, (2, 0, 0)])
            stats['isolate'] += 1
        live = names
        assert len(tape) == 1 + 2*len(live) + 3*pendants
        if n <= 7:
            colours, actual = interpret(tape, n, 3, directed)
            assert {x for x, c in enumerate(colours) if c >= 0} == set(live)
            assert actual == {(x, y) for x, y in graph if x in live and y in live}
            stats['intermediate tapes'] += 1
    assert len(tape) <= 5*n + 1
    assert all(i != 0 for op, i, _ in tape if op in (3, 4))
    assert all(j != 0 for op, _, j in tape if op == 4)
    read(tape, n, 3, directed, graph)
    if directed:
        read(tape, n, 3, False, target(edges, False))
    stats['completed tapes'] += 1


def check(n, order, stats):
    edges = covers(n, order)
    results = []
    for directed in (False, True):
        graph = target(edges, directed)
        removed, stuck = peel(n, graph)
        if n <= 7:
            assert (not stuck) == hereditary(n, graph, stats)
        if not stuck:
            restore(n, edges, directed, removed, stats)
        stats['readings'] += 1
        results.append(not stuck)
    assert not results[1] or results[0]
    stats['orders'] += 1
    return tuple(results)


def small_orders():
    stats = Counter()
    for n in range(7):
        # Every finite order has a topological numbering. Also test all
        # labellings through five names to vary the greedy choices.
        cases = orders(n) if n == 6 else {
            rename(r, p) for r in orders(n) for p in permutations(range(n))}
        for order in cases:
            symmetric, directed = check(n, order, stats)
            assert symmetric == directed
            if n <= 4:
                assert directed
    assert stats['orders'] == 4474 + 4824
    assert stats['stuck subsets'] and stats['multiple twins']
    assert stats['twin'] > stats['twin over degree at most one'] > 0
    return stats


def boundaries():
    stats = Counter()
    pentagon = frozenset({(0, 1), (1, 2), (3, 2), (3, 4), (0, 4)})
    order = pentagon | {(0, 2)}
    assert covers(5, order) == pentagon
    assert check(5, order, stats) == (False, False)
    # Two diamonds sharing a middle vertex 2. Each bottom and its top
    # have the same undirected row but opposite incident orientations.
    edges = frozenset({(0, 2), (0, 3), (2, 5), (3, 5),
                       (1, 2), (1, 4), (2, 6), (4, 6)})
    diamonds = edges | {(x, y) for x in (0, 1) for y in (5, 6)}
    assert covers(7, diamonds) == edges
    assert peel(7, edges) == ([], list(range(7)))
    assert len(peel(7, target(edges, False))[0]) == 7
    for names in permutations(range(7)):
        assert check(7, rename(diamonds, names), stats) == (True, False)
    return stats


def half_graphs():
    stats = Counter()
    rng = Random(86196)
    for m in (2, 3, 4, 8, 16, 32):
        n = 2*m
        order = frozenset((i, m+j) for i in range(m) for j in range(i, m))
        assert covers(n, order) == order
        # No two profiles agree. For m >= 3 the first two sources
        # and the last two sinks induce a four-cycle in the quotient.
        neighbours = [{y for x, y in target(order, False) if x == v} for v in range(n)]
        assert len(set(map(frozenset, neighbours))) == n
        if m >= 3:
            assert {n-2, n-1} <= neighbours[0] & neighbours[1]
        cases = permutations(range(n)) if n <= 6 else (
            rng.sample(range(n), n) for _ in range(24))
        for names in cases:
            assert check(n, rename(order, names), stats) == (True, True)
    assert stats['orders'] == 24 + 720 + 4*24
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    print('labelled through five and naturally numbered at six', dict(sorted(small_orders().items())))
    print('pentagon and all numberings of shared diamonds', dict(sorted(boundaries().items())))
    print('half-graphs', dict(sorted(half_graphs().items())))
