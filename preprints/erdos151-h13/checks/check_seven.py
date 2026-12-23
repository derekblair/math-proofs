"""Check the full (7,19,37) cover through 131 edges in rational arithmetic.

Each orbit consists of profiles with one row of seven and five of six.
The private sizes determine the allowed permutations. No inventory filter
is needed. Only the upper bound on the edge total is used.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from base_refutations import classes_of, system
from count_seven import MARKS, PERMS, count, mask, sorted_vectors
from hit_floor import inside, mass_row
from label_classes import CUTOFF, floor, key
from silent_classes import alternative, refuted, unknowns


def contact_rows(c):
    """Lower supporting lines for the edge floor after removing blank neighbors."""
    for a in c:
        if len(a) < 2:
            continue
        n = sum(c[b] for b in inside(c, a))
        cap = 2 + len(a)
        # The neighbors of a member are independent, so at most three are blank.
        # Each removed blank sees the chosen member and another blank
        # (an isolated blank leaves six vertices with independence at most two).
        # Together with group i the d blanks require at least d+g_i-4 edges.
        points = [(d, floor(cap, n-1-d) + 2*d + sum(max(0, d+c.get((i,), 0)-4) for i in a))
                  for d in range(4) if n-1-d < CUTOFF[cap]]
        if not points:
            yield {}, ">=", 1
            continue
        edge = key((), a)
        yield {edge: 1}, ">=", c[a] * points[0][0]
        yield {edge: 1}, "<=", 3 * c[a]
        slopes = {Fraction(0)} | {Fraction(y-x, j-i) for (i, x), (j, y) in combinations(points, 2)}
        for slope in sorted(slopes):
            bound = min(y - slope*d for d, y in points)
            p, q = slope.numerator, slope.denominator
            row = {k: q*c[a] for k in mass_row(c, a)}
            row[edge] -= p
            assert (bound*q).denominator == 1
            yield row, ">=", int(bound*q)*c[a]


def check_tree(c, rows, tree, stats):
    """Verify every branch with the rows inherited from its ancestors."""
    if "farkas" in tree:
        terms = tree["farkas"]
        assert all(type(i) is int and 0 <= i < len(rows) for i, _ in terms)
        assert refuted(rows, terms)
        stats["leaves"] += 1
        stats["terms"] += len(terms)
        return
    if "double" in tree:
        a = tuple(tree["double"])
        assert len(a) == 2 and a in c
        cases = [(tree[name], [alternative(c, a, silent)])
                 for name, silent in (("hit", False), ("silent", True))]
        stats["binary"] += 1
    elif "split" in tree:
        a = tuple(tree["split"])
        assert len(a) >= 2 and a in c
        branches = tree["branches"]
        assert [k for k, _ in branches] == list(range(3*c[a] + 1))
        cases = [(child, [({key((), a): 1}, "=", v)]) for v, child in branches]
        stats["contacts_split"] += 1
    else:
        pair = tuple(map(tuple, tree["var"]))
        k = tree["at"]
        assert pair in unknowns(c) and type(k) is int
        cases = [(tree["low"], [({pair: 1}, "<=", k)]),
                 (tree["high"], [({pair: 1}, ">=", k+1)])]
        stats["integer"] += 1
    for child, extra in cases:
        check_tree(c, rows + extra, child, stats)


def main():
    if not __debug__:
        raise RuntimeError("checks require assertions")
    vectors = sorted_vectors(19)
    seen = {v: set() for v in vectors}
    perms = {v: [f for f in PERMS if tuple(v[i] for i in f) == v] for v in vectors}
    sizes = Counter()
    for path in sorted(HERE.glob("seven_*.json")):
        stats = Counter()
        for groups, labels, tree in json.loads(path.read_text()):
            v = tuple(groups)
            labs = sorted(map(tuple, labels), key=lambda a: (len(a), a))
            assert len(labs) == 8
            assert all(len(a) >= 2 and tuple(sorted(set(a))) == a and
                       set(a) <= set(MARKS) for a in labs)
            assert sorted(v[i] + sum(i in a for a in labs) for i in MARKS) == [6]*5 + [7]
            orbit = {tuple(sorted(mask(f[i] for i in a) for a in labs)) for f in perms[v]}
            assert seen[v].isdisjoint(orbit)
            seen[v].update(orbit)
            sizes[v] += 1
            stats["profiles"] += len(orbit)
            stats["classes"] += 1
            c = classes_of(7, v, labs)
            rows = system(c, 131)
            assert rows[0][1:] == ("=", 131)
            rows[0] = (rows[0][0], "<=", 131)
            if "contacts" in tree:
                rows.extend(contact_rows(c))
                tree = tree["contacts"]
                stats["contacts"] += 1
            check_tree(c, rows, tree, stats)
        print(path.name, stats, flush=True)
    # Each validated profile belongs to the universe counted independently.
    for v in vectors:
        assert (sizes[v], len(seen[v])) == count(v)
        print(v, sizes[v], len(seen[v]), flush=True)
    assert sum(sizes.values()) == 15647 and sum(map(len, seen.values())) == 250683


if __name__ == "__main__":
    main()
