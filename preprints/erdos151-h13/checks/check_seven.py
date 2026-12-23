"""Check the full (7,19,37) cover at 131 edges in rational arithmetic.

Each orbit consists of profiles with one row of seven and five of six.
The private sizes determine the allowed permutations. No inventory filter
is needed. A positive multiplier on the edge total uses its lower bound.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from base_refutations import classes_of, system
from count_seven import MARKS, PERMS, count, mask, sorted_vectors
from hit_floor import hit_floor, mass_row, key
from silent_classes import alternative, refuted


def check_tree(c, rows, tree, stats):
    """Return whether any leaf uses the lower bound on the edge total."""
    if "farkas" in tree:
        terms = tree["farkas"]
        assert all(type(i) is int and 0 <= i < len(rows) for i, _ in terms)
        assert refuted(rows, terms)
        stats["leaves"] += 1
        stats["terms"] += len(terms)
        return any(i == 0 and Fraction(q) > 0 for i, q in terms)
    if "double" in tree:
        a = tuple(tree["double"])
        assert len(a) == 2 and a in c
        cases = [(tree[name], [alternative(c, a, silent)])
                 for name, silent in (("hit", False), ("silent", True))]
        stats["binary"] += 1
    else:
        a = tuple(tree["class"])
        assert len(a) >= 2 and a in c
        branches = tree["branches"]
        assert [k for k, _ in branches] == ["silent", *range(1, c[()] * c[a] + 1)]
        cases = [(branches[0][1], [alternative(c, a, True)])]
        for v, child in branches[1:]:
            assert type(v) is int
            extra = [({key((), a): 1}, "=", v)]
            floor = hit_floor(c, a, v // c[a])
            # Omitting an impossible cutoff only weakens the system.
            if floor is not None:
                extra.append((mass_row(c, a), ">=", floor))
                if v < c[a]:
                    extra.append(alternative(c, a, True))
            cases.append((child, extra))
        stats["refined"] += 1
    lower = False
    for child, extra in cases:
        lower |= check_tree(c, rows + extra, child, stats)
    return lower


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
            if check_tree(c, system(c, 131), tree, stats):
                stats["lower"] += 1
                stats["lower_profiles"] += len(orbit)
        print(path.name, stats, flush=True)
    # Each validated profile belongs to the universe counted independently.
    for v in vectors:
        assert (sizes[v], len(seen[v])) == count(v)
        print(v, sizes[v], len(seen[v]), flush=True)
    assert sum(sizes.values()) == 15647 and sum(map(len, seen.values())) == 250683


if __name__ == "__main__":
    main()
