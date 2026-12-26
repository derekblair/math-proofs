"""Every configuration of three count triples with at most 131 edges is refuted by the rows on the classes.

count_triples.py lists 62 count triples at 131 edges. This check takes the
three of them with the most blanks: (8, 16, 36), (8, 17, 36) and (7, 19, 36).
A configuration of a triple gives the size of each private group and one
label of at least two marks for each other residual vertex, with rows of six
to eight vertices. Two configurations are equivalent when a renaming of the
marks carries one to the other. The check enumerates every multiset of labels
with the incidences of the triple and rows of six to eight vertices, and
keeps one configuration per class of renamings: 932, 2834 and 731. This is
every configuration of these triples, also those that fail `PartnerInventory`
at the level of the classes. The earlier revision kept only the 656, 895 and
482 classes that satisfy it.

For every configuration the file `base_refutations.json` lists rational
multipliers for rows of `label_classes.system` at 131 edges. The multipliers
are nonnegative on lower bounds and nonpositive on upper bounds, their
combination has coefficients at most zero on every unknown, and their
combined bound is positive. No certificate
uses the lower bound on the edge total, and no other row depends on the total,
so each certificate refutes its configuration at every total of at most 131.
So no nonnegative counts of edges between the
classes satisfy the rows: the upper edge total, the degree caps, the caps between
and inside classes, Lean's cutoffs and edge floors inside the 64 sets of
marks, the blank contacts, the edges between private groups, a blank
neighbor for a double with fourteen vertices in its graph, and a neighbor in
every other row. One configuration, number 35 of (8, 16, 36), needs one
alternative of silent_classes.py, at the double (0, 4); its entry is a tree
with two leaves. The check verifies
every certificate in exact arithmetic and confirms that the representatives
are exactly the classes of renamings.

These are the rows whose counterparts Lean proves sound for configurations
with any class sizes and edge total (`RamseyClassSound`); the earlier
revision fixed them to the sizes of (6, 20, 36). Lean checks the certificates
(`RamseyBase131T*`, from gen_leaves.py) and proves that the configurations
cover all labelings of the three triples (`RamseyCover131T*`, from
gen_cover.py). Nothing here describes a graph.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from label_classes import MARKS, system
from silent_classes import leaves

HERE = Path(__file__).resolve().parent
EDGES = 131
TRIPLES = {(8, 16, 36): 932, (8, 17, 36): 2834, (7, 19, 36): 731}
MARKS = tuple(MARKS)
LABELS = [c for r in range(2, 7) for c in combinations(MARKS, r)]
ORDER = {label: i for i, label in enumerate(LABELS)}


def classes_of(blank, groups, multi):
    classes = {(): blank}
    for a in MARKS:
        classes[(a,)] = groups[a]
    for lab in multi:
        classes[lab] = classes.get(lab, 0) + 1
    return {a: n for a, n in classes.items() if n}


def multisets(count, incidences, low, high):
    """The multisets of `count` labels with total size `incidences` and each mark
    in `low[a] .. high[a]` of the labels. The labels of a multiset are in the
    order of `LABELS`, so each multiset is listed once."""

    def extend(start, remaining, deg, size_left, chosen):
        if remaining == 0:
            if size_left == 0 and all(deg[a] >= low[a] for a in MARKS):
                found.append(tuple(chosen))
            return
        for lab in LABELS:
            if ORDER[lab] < ORDER[start] or len(lab) > size_left - 2 * (remaining - 1):
                continue
            if size_left - len(lab) < 2 * (remaining - 1):
                break
            deg2 = list(deg)
            for a in lab:
                deg2[a] += 1
            if any(deg2[a] > high[a] or deg2[a] + remaining - 1 < low[a] for a in MARKS):
                continue
            extend(lab, remaining - 1, deg2, size_left - len(lab), chosen + [lab])

    found = []
    extend(LABELS[0], count, [0] * 6, incidences, [])
    return found


def canonical(groups, labels):
    """The key of the class of a configuration: its group sizes must be
    nonincreasing; the labels are replaced by their least renaming that keeps
    the group sizes."""
    assert list(groups) == sorted(groups, reverse=True)
    keep = [perm for perm in permutations(MARKS) if all(groups[perm[a]] == groups[a] for a in MARKS)]
    return (tuple(groups),
            min(tuple(sorted(tuple(sorted(perm[a] for a in lab)) for lab in labels)) for perm in keep))


def configurations(t, p, s):
    """The classes of renamings of a triple, as a set of keys.

    The key is the nonincreasing vector of the group sizes and the least
    sorted multiset of labels over the renamings that keep that vector.
    Every configuration of the triple occurs, whether or not it satisfies
    `PartnerInventory` at the level of the classes."""
    count, incidences = 34 - t - p, s - p
    if count < 0 or not 2 * count <= incidences <= 6 * count:
        return set()
    keys, seen = set(), set()
    for groups in product(range(0, 5), repeat=6):
        if sum(groups) != p or list(groups) != sorted(groups, reverse=True):
            continue
        low = [max(0, 6 - groups[a]) for a in MARKS]
        high = [8 - groups[a] for a in MARKS]
        if sum(high) < incidences or sum(low) > incidences:
            continue
        keep = [perm for perm in permutations(MARKS) if all(groups[perm[a]] == groups[a] for a in MARKS)]
        for multi in multisets(count, incidences, low, high):
            key = min(tuple(sorted(tuple(sorted(perm[a] for a in lab)) for lab in multi)) for perm in keep)
            if (groups, key) in seen:
                continue
            seen.add((groups, key))
            keys.add((groups, key))
    return keys


def main():
    data = json.loads((HERE / "base_refutations.json").read_text())
    assert set(data) == {str(t) for t in TRIPLES}
    total = 0
    for text, entries in data.items():
        triple = tuple(int(x) for x in text.strip("()").split(","))
        orbits = configurations(*triple)
        assert len(orbits) == TRIPLES[triple], (triple, len(orbits))
        assert len(entries) == len(orbits)
        seen = set()
        tally = {"leaves": 0, "alternatives": 0, "splits": 0}
        for groups, labels, leaf in entries:
            # The file lists the least member of each class, with the certificate
            # of that member.
            key = canonical(groups, [tuple(lab) for lab in labels])
            assert key in orbits and key not in seen, (triple, key)
            seen.add(key)
            # the rows of `system` follow the order of the classes: the labels of
            # two marks first, then those of three, and so on
            multi = sorted((tuple(lab) for lab in labels), key=lambda lab: (len(lab), lab))
            classes = classes_of(triple[0], groups, multi)
            rows = system(classes, EDGES)
            # only the upper bound of the edge total may be used
            assert rows[0][1:] == ("=", EDGES)
            rows[0] = (rows[0][0], "<=", EDGES)
            leaves(classes, rows, leaf, tally)
        assert seen == set(orbits)
        total += len(entries)
        assert tally == {"leaves": len(entries) + (triple == (8, 16, 36)),
                         "alternatives": int(triple == (8, 16, 36)), "splits": 0}, (triple, tally)
        print(f"{triple}: {len(entries)} configurations, refuted by {tally['leaves']} certificates")
    assert total == 4497


if __name__ == "__main__":
    main()
