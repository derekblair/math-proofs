"""Two extrema per occupied label. Check every table, then count literal subsets."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from jump_orientation_replay import convert, evaluate, feasible, source
from jump_required_subsets_signed_replay import cover_reduction, weak_orders

stats = Counter()


def clean(table):
    return {key: val for key, val in table.items() if val}


def pack(tokens):
    dense = {x: i for i, x in enumerate(sorted({v for v, _ in tokens.values()}))}
    return tuple(sorted((p, dense[v], free) for p, (v, free) in tokens.items()))


@cache
def reference(colors, edges):
    """Signed sum on all actual vertices, including hidden rank classes."""
    tab = Counter()
    labels = dict(colors)
    for w in weak_orders(len(colors)):
        f = dict(zip(labels, w))
        if any(f[x] > f[y] for x, y in edges):
            continue
        ties = [(x, y) for x, y in edges if f[x] == f[y]]
        used = [{y for _, y in ties}, {x for x, _ in ties}]
        if any(len(u) < len(ties) for u in used):
            continue
        tok = {}
        for i in set(labels.values()):
            group = [x for x in labels if labels[x] == i]
            for out, extreme in enumerate((min, max)):
                rank = extreme(f[x] for x in group)
                hits = [x for x in group if f[x] == rank]
                tok[i, out] = rank, len(hits) == 1 and hits[0] not in used[out]
        tab[pack(tok), len(ties)] += (-1)**(len(set(w)) + len(ties))
    return clean(tab)


def coalesce(triples):
    result = {}
    for p, x, free in triples:
        if p in result:
            y, _ = result[p]
            if x == y:
                stats["multiple extrema"] += 1
                free = False
            elif (x < y) == bool(p[1]):
                continue
        result[p] = x, free
    return pack(result)


@cache
def weave(a, b):
    """All paired increasing injections with jointly dense image."""
    if not (a and b):
        return [(tuple(range(a)), tuple(range(b)), a+b)]
    return [(u + (m,)*i, v + (m,)*j, m+1)
            for i, j in ((1, 0), (0, 1), (1, 1))
            for u, v, m in weave(a-i, b-j)]


def combine(left, right):
    table = Counter()
    for (s, i), x in left.items():
        a = len({r for _, r, _ in s})
        for (t, j), y in right.items():
            b = len({r for _, r, _ in t})
            for u, v, m in weave(a, b):
                key = coalesce([(p, u[r], h) for p, r, h in s] +
                               [(p, v[r], h) for p, r, h in t])
                table[key, i+j] += x*y*(-1)**(a+b+m)
                stats["merged orders"] += 1
    return clean(table)


def insert(table, i, j):
    a, b = (i, 1), (j, 0)
    result = Counter()
    for (s, n), coeff in table.items():
        d = {p: (r, h) for p, r, h in s}
        if a not in d or b not in d or d[a][0] < d[b][0]:
            result[s, n] += coeff
        elif d[a][0] == d[b][0]:
            if d[a][1] and d[b][1]:
                stats["accepted ties"] += 1
                d[a] = d[b] = d[a][0], False
                result[pack(d), n+1] -= coeff
            else:
                stats["rejected ties"] += 1
    return clean(result)


def solve(t, later, audit=True):
    """later tests whether a higher link will supply the whole rectangle."""
    op, *args = t
    if op == "empty":
        colors, edges, tab = {}, set(), {((), 0): 1}
    elif op == "leaf":
        x, i = args
        colors, edges = {x: i}, set()
        tab = {((((i, 0), 0, True), ((i, 1), 0, True)), 0): -1}
    elif op == "fork":
        a, e, left = solve(args[0], later, audit)
        b, f, right = solve(args[1], later, audit)
        colors, edges, tab = a | b, e | f, combine(left, right)
    elif op == "paint":
        i, j, child = args
        new = lambda k: j if k == i else k
        colors, edges, old = solve(child, lambda u, v: later(new(u), new(v)), audit)
        colors = {x: new(k) for x, k in colors.items()}
        result = Counter()
        for (s, n), coeff in old.items():
            result[coalesce(((new(k), o), r, h) for (k, o), r, h in s), n] += coeff
        tab = clean(result)
    else:
        i, j, child = args
        assert op == "link" and i != j
        colors, edges, tab = solve(child, lambda u, v: (u, v) == (i, j) or later(u, v), audit)
        rect = {(x, y) for x in colors if colors[x] == i for y in colors if colors[y] == j}
        assert not edges & rect
        if later(i, j):
            stats["shadowed links"] += 1
        else:
            edges |= rect
            tab = insert(tab, i, j)
    if audit:
        key = tuple(sorted(colors.items())), tuple(sorted(edges))
        assert tab == reference(*key), (key, tab, reference(*key))
    stats["tables"] += 1
    stats["rows"] += len(tab)
    return colors, edges, tab


def coefficients(n, tab):
    histogram = Counter()
    for (_, j), coeff in tab.items():
        histogram[j] += coeff*(-1)**n
    return clean(histogram)


def check(t, names, n, edges, family):
    _, actual, _ = evaluate(t, names, True)
    colors, live, tab = solve(t, lambda _i, _j: False)
    assert set(colors) == set(range(n)) and actual == live == edges
    histogram = coefficients(n, tab)
    assert histogram == Counter(map(len, family))
    assert max(histogram) == max(map(len, family))
    stats["expressions"] += 1


def union(ts):
    if len(ts) == 1:
        return ts[0]
    mid = len(ts)//2
    return "fork", union(ts[:mid]), union(ts[mid:])


def path(first, length):
    t = ("leaf", first, 0)
    for x in range(first+1, first+length):
        t = ("link", 0, 1, ("fork", t, ("leaf", x, 1)))
        t = ("paint", 1, 0, ("paint", 0, 2, t))
    return "paint", 0, 2, t


def large():
    """Closed forms, with a separate check of the final graph in each case."""
    def verify(t, k, n, edges, expected):
        _, actual, _ = evaluate(t, range(k), True)
        colors, live, tab = solve(t, lambda _i, _j: False, audit=False)
        assert set(colors) == set(range(n)) and actual == live == edges
        assert coefficients(n, tab) == expected
        print(f"n={n} k={k} subsets={sum(expected.values())} peak={max(expected.values())}")

    # Each required subset can be realized by concatenating the chains.
    for copies, length in [(1, 64), (4, 36)]:
        n = copies*length
        term = union([path(i, length) for i in range(0, n, length)])
        graph = {(i-1, i) for i in range(n) if i % length}
        verify(term, 3, n, graph, {j: comb(n-copies, j) for j in range(n-copies+1)})

    def independent(ids, label):
        return union([("leaf", i, label) for i in ids])

    verify(independent(range(128), 0), 1, 128, set(), {0: 1})
    # Only the last lower and first upper vertex can form a bump.
    for a, b in [(1, 127), (127, 1), (64, 64)]:
        bottom, top = range(a), range(a, a+b)
        both = ("fork", independent(bottom, 0), independent(top, 1))
        term = ("link", 0, 1, ("link", 0, 1, both))
        verify(term, 2, a+b, set(product(bottom, top)), {0: 1, 1: a*b})


def main():
    rng = Random(19630)
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, v in zip(pairs, bits) if v])
                  for bits in product((0, 1), repeat=len(pairs))}
        for graph in sorted(graphs):
            edges = set(graph)
            family = feasible(n, edges)
            t, k = source(n, edges, True, rng, False)
            check(t, range(k), n, edges, family)
            t, k = source(n, edges, False, rng, False)
            names = list(product(range(k), (False, True), (False, True)))
            oriented, _ = convert(t, edges, names, False, Counter())
            check(oriented, names, n, edges, family)
            stats["orders"] += 1
    # Only part of the final rectangle is already present below the relabel.
    a = ("link", 0, 1, ("fork", ("leaf", 0, 0), ("leaf", 1, 1)))
    b = ("fork", ("leaf", 2, 2), ("empty", 1))
    t = ("link", 2, 1, ("paint", 0, 2, ("fork", a, b)))
    edges = {(0, 1), (2, 1)}
    check(t, range(3), 3, edges, feasible(3, edges))
    print(dict(sorted(stats.items())))
    print(reference.cache_info())
    large()


if __name__ == "__main__":
    main()
