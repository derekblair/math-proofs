"""Compile directed presentations to cover expressions and run the signed tables."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from jump_extrema_tables_replay import coefficients, solve
from jump_orientation_replay import evaluate
from jump_required_subsets_signed_replay import cover_reduction, direct


def presentation(vertices, arcs, rng):
    """Merge vertices with equal *outside* contacts after each union."""
    if not vertices:
        return ("empty", 0), {}
    if len(vertices) == 1:
        x, = vertices
        return ("leaf", x, x), {x: x}
    mid = rng.randrange(1, len(vertices))
    l, a = presentation(vertices[:mid], arcs, rng)
    r, b = presentation(vertices[mid:], arcs, rng)
    t, colors = ("fork", l, r), a | b
    for i, j in sorted({(colors[x], colors[y]) for x, y in arcs
                        if (x in a and y in b) or (x in b and y in a)}):
        t = "link", i, j, ("link", i, j, t)
    # A class name is always one of its vertices. Siblings use disjoint names.
    dest = {}
    for i in sorted(set(colors.values())):
        profile = (frozenset(y for x, y in arcs if x == i and y not in colors),
                   frozenset(x for x, y in arcs if y == i and x not in colors))
        j = dest.setdefault(profile, i)
        if j != i:
            t = "paint", i, j, t
            colors = {x: j if c == i else c for x, c in colors.items()}
    return t, colors


def closure(vertices, arcs):
    """Forward search from each vertex, including paths that cross a cut twice."""
    succ = {x: {v for u, v in arcs if u == x and v in vertices} for x in vertices}
    reach = set()
    for x in vertices:
        todo = set(succ[x])
        while todo:
            y = todo.pop()
            if (x, y) not in reach:
                assert x != y
                reach.add((x, y))
                todo.update(succ[y])
    return reach


def masks(x, colors, reach):
    return ({j for y, j in colors.items() if (x, y) in reach},
            {j for y, j in colors.items() if (y, x) in reach})


def all_cuts(n, arcs, reach, hasse, stats):
    """Test every subset with the coarsest base classes allowed by the cut."""
    for bits in product((0, 1), repeat=n):
        stats["cuts"] += 1
        outside = [x for x, b in enumerate(bits) if not b]
        if not outside:
            continue

        def contacts(x, graph):
            return tuple(((x, z) in graph, (z, x) in graph) for z in outside)

        base = {x: contacts(x, arcs) for x, b in enumerate(bits) if b}
        for x, y in combinations(base, 2):
            if base[x] != base[y]:
                continue
            stats["twins"] += 1
            out_x, in_x = masks(x, base, reach)
            out_y, in_y = masks(y, base, reach)
            same = contacts(x, hasse) == contacts(y, hasse)
            if out_x == out_y and in_x == in_y:
                assert same and contacts(x, reach) == contacts(y, reach)
                stats["equal profiles"] += 1
            if not same:
                stats["different covers"] += 1
                stats["successors only"] += in_x == in_y
                stats["predecessors only"] += out_x == out_y


def through_spare(t, old, new, size, stats):
    """Each occupied label must have one destination. Only emit live moves."""
    rename = {}
    for x, i in old.items():
        assert rename.setdefault(i, new[x]) == new[x]
    stats["mergers"] += len(rename) - len(set(rename.values()))
    for i, j in sorted(rename.items()):
        assert i < 2*size and j < 2*size
        t = "paint", i, 2*size + j % size, t
    for j in sorted(set(rename.values())):
        t = "paint", 2*size + j % size, j, t
    return t


def check_cut(t, base, new, k, vertices, arcs, reach, hasse, stats):
    """Read back the emitted term and check both directions at this cut."""
    labels, edges, _ = evaluate(t, range(3*k*4**k), True)
    assert labels == new
    assert edges == {(x, y) for x, y in hasse if x in base and y in base}
    internal = closure(base, arcs)
    stats["reentry cuts"] += any(
        x in base and y in base and (x, y) not in internal for x, y in reach)
    for x, y in combinations(base, 2):
        if base[x] != base[y]:
            continue
        for z in vertices - base.keys():
            if new[x] == new[y]:
                for graph in (reach, hasse):
                    assert ((x, z) in graph) == ((y, z) in graph)
                    assert ((z, x) in graph) == ((z, y) in graph)
            else:
                # Omitting just one of the two masks can destroy uniformity.
                delta = (new[x] // k) ^ (new[y] // k)
                if delta < 2**k and ((x, z) in hasse) != ((y, z) in hasse):
                    stats["successor needed"] += 1
                if delta % 2**k == 0 and ((z, x) in hasse) != ((z, y) in hasse):
                    stats["predecessor needed"] += 1
    stats["cuts checked"] += 1


def compile_covers(term, k, vertices, arcs, reach, hasse, stats, audit):
    size = k*4**k

    def signatures(colors, bank):
        result = {}
        for x, i in colors.items():
            out, inc = masks(x, colors, reach)
            bits = sum(1 << j for j in out) + sum(1 << (k+j) for j in inc)
            result[x] = bank*size + i + k*bits
        return result

    def visit(node, bank):
        op, *args = node
        if op == "empty":
            return ("empty", bank*size + args[0]), {}, {}
        if op == "leaf":
            x, i = args
            return ("leaf", x, bank*size + i), {x: i}, {x: bank*size + i}
        if op == "fork":
            l, a, left = visit(args[0], 0)
            r, b, right = visit(args[1], 1)
            t, base, old = ("fork", l, r), a | b, left | right
            cross = {(old[x], old[y]) for x, y in hasse
                     if (x in a and y in b) or (x in b and y in a)}
            for i, j in sorted(cross):
                assert i // size != j // size
                t = "link", i, j, t
            stats["rectangles"] += len(cross)
        else:
            i, j, child = args
            t, base, old = visit(child, bank)
            if op == "link":
                return t, base, old
            assert op == "paint"
            base = {x: j if c == i else c for x, c in base.items()}
        new = signatures(base, bank)
        t = through_spare(t, old, new, size, stats)
        if audit:
            check_cut(t, base, new, k, vertices, arcs, reach, hasse, stats)
        return t, base, new

    return visit(term, 0)


def check(term, n, k, arcs, stats, expected=None):
    colors, actual, length = evaluate(term, range(k), True)
    assert set(colors) == set(range(n)) and actual == arcs
    reach = closure(colors, actual)
    hasse = {(x, y) for x, y in actual
             if not any((x, z) in reach and (z, y) in reach for z in colors)}
    assert hasse == set(cover_reduction(n, arcs))
    out, base, new = compile_covers(term, k, set(colors), actual, reach, hasse,
                                    stats, expected is None)
    p = 3*k*4**k
    labels, edges, emitted = evaluate(out, range(p), True)
    assert base == colors and labels == new and edges == hasse
    assert emitted <= length*(min(n, p)+1)**2
    final, live, tab = solve(out, lambda _i, _j: False, audit=False)
    assert final == labels and live == edges
    hist = coefficients(n, tab)
    if expected is None:
        expected = direct(n, arcs)
    assert hist == expected and max(hist) == max(expected)
    stats["terms"] += 1
    stats["redundant"] += arcs != hasse
    stats["removed arcs"] += len(arcs - hasse)
    stats["emitted"] += emitted
    return reach, hasse


def main():
    rng, stats, cuts = Random(19631), Counter(), Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for bits in product((0, 1), repeat=len(pairs)):
            arcs = {e for e, b in zip(pairs, bits) if b}
            order = list(range(n))
            rng.shuffle(order)
            t, _ = presentation(order, arcs, rng)
            reach, hasse = check(t, n, max(n, 1), arcs, stats)
            all_cuts(n, arcs, reach, hasse, cuts)
    assert all(stats[key] for key in ("reentry cuts", "successor needed", "predecessor needed"))
    assert cuts["cuts"] == 33867 and stats["terms"] == 1100
    print(dict(sorted(stats.items())))
    print(dict(sorted(cuts.items())))

    # A two-colour transitive tournament. At each step join every old
    # vertex to the new one before merging it into their common colour.
    n = 24
    t = "leaf", 0, 0
    for x in range(1, n):
        t = "paint", 1, 0, ("link", 0, 1, ("fork", t, ("leaf", x, 1)))
    large = Counter()
    check(t, n, 2, set(combinations(range(n), 2)), large,
          {j: comb(n-1, j) for j in range(n)})
    print(f"n={n} k=2", dict(sorted(large.items())))


if __name__ == "__main__":
    main()
