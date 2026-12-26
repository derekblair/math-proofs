"""Compare row-major passes with set operations, then check promised outputs."""

from collections import Counter
from itertools import combinations, product

from jump_automatic_replay import closure, realize
from jump_orientation_replay import feasible
from jump_required_subsets_signed_replay import cover_reduction


def machine(n, order, word):
    # Work from the order matrix. Missing flags default to false.
    vertices = range(n)
    pairs = list(product(vertices, repeat=2))
    flags = word + (False,) * (2*n)
    square = [(x, y) in order and flags[2*x+1] and flags[2*y]
              and not any((x, z) in order and (z, y) in order for z in vertices)
              for x, y in pairs]
    yield square
    for _ in vertices:
        def forced(u, y):
            return square[u*n+y] and all(v == y or not square[u*n+v] for v in vertices)

        square = [square[x*n+y] and all(u == x or not forced(u, y) for u in vertices)
                  for x, y in pairs]
        yield square


def check(n, edges, order, word, stats):
    # Interpret the prefix directly by matching questions with answers.
    slots = {(x, out) for (x, out), b in zip(product(range(n), (False, True)), word) if b}
    candidates = {(x, y) for x, y in edges if (x, True) in slots and (y, False) in slots}
    changes = 0
    for k, square in enumerate(machine(n, order, word)):
        if k:
            counts = Counter(x for x, _ in candidates)
            deleted = {(x, y) for u, v in candidates if counts[u] == 1
                       for x, y in candidates if x != u and y == v}
            candidates -= deleted
            changes += bool(deleted)
        assert len(square) == n*n
        assert {divmod(i, n) for i, active in enumerate(square) if active} == candidates
        stats["squares"] += 1
    assert k == n
    stats["words"] += 1
    stats["max changes"] = max(stats["max changes"], changes)
    return candidates


def flags(n, selection):
    sources = {x for x, _ in selection}
    sinks = {y for _, y in selection}
    return tuple(i in side for i in range(n) for side in (sinks, sources))


def audit(n, graph, stats, exhaustive):
    edges, order = set(graph), closure(n, graph)
    family = feasible(n, edges)
    by_word = {flags(n, s): s for s in family}
    assert len(by_word) == len(family)
    best = max(map(len, family))
    words = product((False, True), repeat=2*n) if exhaustive else sorted(by_word)
    for word in words:
        result = check(n, edges, order, word, stats)
        if word in by_word:
            assert result == by_word[word]
            w = realize(n, order, edges, result)
            assert sorted(w) == list(range(n))
            assert all(w.index(x) < w.index(y) for x, y in order)
            bumps = set(zip(w, w[1:])) & order
            assert result <= bumps
            stats["realized"] += 1
            if len(result) == best:
                assert result == bumps
                stats["optimal"] += 1
            assert check(n, edges, order, word + (True, False), stats) == result
            stats["long"] += 1
            if n:
                # The last slot need not be redundant after reversing a graph.
                check(n, edges, order, word[:-1], stats)
                stats["short"] += 1
        else:
            stats["infeasible words"] += 1
    stats["graphs"] += 1


def main():
    small, reverse = Counter(), Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                  for bits in product((False, True), repeat=len(pairs))}
        for graph in sorted(graphs):
            audit(n, graph, small, True)
            audit(n, {(n-1-x, n-1-y) for x, y in graph}, reverse, False)
    print("forward", dict(sorted(small.items())))
    print("reversed numbering", dict(sorted(reverse.items())))
    m = 16
    edges = {(x, m+y) for x in range(m) for y in range(x, m)}
    matching = {(i, m+i) for i in range(m)}
    stats = Counter()
    assert check(2*m, edges, edges, flags(2*m, matching), stats) == matching
    assert stats["max changes"] == m-1
    print("32 vertices", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
