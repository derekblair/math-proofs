"""Label-class counts with one alternative at each class.

label_classes.py states necessary conditions on the numbers of edges between
label classes. This check adds an alternative for a class C of residual
vertices with the same nonempty label. Either every member of C has a blank
neighbor, so at least |C| edges join C to the blanks, or some member z has
none. In the second case z has no neighbor among the vertices with labels
inside C, because every nonempty label there meets the label of z. Adding z
to an independent set of the others keeps it independent with all labels
inside C. The others therefore have independence number at most 2 + |C|.
They span at least Lean's floor for their order, and the second case is
impossible at Lean's cutoff. The edge counts are integers, so splitting one
count into x <= k and x >= k + 1 covers both cases.

For (t, p, s) = (6, 20, 36) at 132 edges Lean proves that the six private
groups have sizes 4, 4, 3, 3, 3 and 3 (RamseyTwinRows). The other eight labels
are doubles, since they carry sixteen incidences, and all six rows have six
entries. After renaming, the groups of four belong to marks 0 and 1. The
doubles then form one of 352 multigraphs with degrees 2, 2, 3, 3, 3, 3 on the
marks. Renaming within {0, 1} and within {2, 3, 4, 5} leaves 21 classes.
silent_classes.json gives a tree for one representative of each class. An
internal node takes both cases of the alternative at one double class, or
both sides of one integer split. A leaf lists rational multipliers for the
rows of label_classes.system and the rows added on its path. They are
nonnegative on lower bounds and nonpositive on upper bounds. The combined
coefficient of every unknown is at most zero while the combined bound is
positive, which nonnegative unknowns cannot satisfy. Every condition is
invariant under renaming the marks, so the 21 trees cover all 352
configurations.

For each of the other eleven triples the file also gives a configuration
satisfying PartnerInventory. It gives integer counts satisfying every row of
label_classes.system and one case of the alternative at every nonblank
class. These conditions therefore exclude (6, 20, 36) and no other remaining
triple. Nothing here describes a graph, and Lean does not prove this
exclusion.
"""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from label_classes import (HERE, MARKS, counts_of, decode, floor, key, partner_inventory,
                           satisfies, system)

EDGES = 132
REMAINING = {(2, 24, 40), (3, 23, 39), (3, 24, 38), (3, 24, 39), (4, 22, 38), (4, 23, 37),
             (4, 23, 38), (4, 24, 37), (4, 24, 38), (5, 21, 37), (5, 22, 37), (6, 20, 36)}
GROUPS = (4, 4, 3, 3, 3, 3)


def unknowns(classes):
    """The pairs of classes that can carry edges, in the order of label_classes.system."""
    pairs = [key(a, b) for a, b in combinations(classes, 2) if not set(a) & set(b)]
    if classes.get((), 0) > 1:
        pairs.append(((), ()))
    return pairs


def alternative(classes, label, silent):
    """The row for one case: a blank neighbor at every member, or a member without one."""
    if not silent:
        return {key((), label): 1}, ">=", classes[label]
    inside = [a for a in classes if set(a) <= set(label)]
    least = floor(2 + len(label), sum(classes[a] for a in inside) - 1)
    if least is None:
        return {}, ">=", 1
    return {p: 1 for p in unknowns(classes) if p[0] in inside and p[1] in inside}, ">=", least


def refuted(rows, multipliers):
    """Check a Farkas certificate in exact arithmetic."""
    total = {}
    bound = Fraction(0)
    for index, text in multipliers:
        coefficients, relation, rhs = rows[index]
        q = Fraction(text)
        assert q != 0 and not (relation == ">=" and q < 0) and not (relation == "<=" and q > 0)
        for p, c in coefficients.items():
            total[p] = total.get(p, 0) + q * c
        bound += q * rhs
    return all(v <= 0 for v in total.values()) and bound > 0


def leaves(classes, rows, tree, tally):
    if "farkas" in tree:
        assert refuted(rows, tree["farkas"]), tree
        tally["leaves"] += 1
        return
    if "double" in tree:
        label = tuple(tree["double"])
        assert len(label) == 2 and label in classes
        tally["alternatives"] += 1
        leaves(classes, rows + [alternative(classes, label, False)], tree["hit"], tally)
        leaves(classes, rows + [alternative(classes, label, True)], tree["silent"], tally)
        return
    p = key(tuple(tree["var"][0]), tuple(tree["var"][1]))
    assert p in unknowns(classes)
    k = tree["at"]
    tally["splits"] += 1
    leaves(classes, rows + [({p: 1}, "<=", k)], tree["low"], tally)
    leaves(classes, rows + [({p: 1}, ">=", k + 1)], tree["high"], tally)


def multigraphs(degrees):
    """Every multiset of pairs of marks with the given number of pairs at each mark."""
    pairs = list(combinations(MARKS, 2))
    found = []

    def extend(i, left, chosen):
        if i == len(pairs):
            if not any(left):
                found.append(chosen)
            return
        a, b = pairs[i]
        for m in range(min(left[a], left[b]) + 1):
            left[a] -= m
            left[b] -= m
            extend(i + 1, left, {**chosen, (a, b): m} if m else chosen)
            left[a] += m
            left[b] += m

    extend(0, list(degrees), {})
    return found


def orbit(doubles):
    """A name for the class of a multigraph under renamings that fix the group sizes."""
    return min(tuple(sorted((tuple(sorted((perm[a], perm[b]))), m) for (a, b), m in doubles.items()))
               for perm in permutations(MARKS) if set(perm[:2]) == {0, 1})


def main():
    data = json.loads((HERE / "silent_classes.json").read_text())
    orbits = {orbit(d) for d in multigraphs([6 - g for g in GROUPS])}
    assert len(multigraphs([6 - g for g in GROUPS])) == 352 and len(orbits) == 21
    seen = set()
    tally = {"leaves": 0, "alternatives": 0, "splits": 0}
    for case in data["excluded"]:
        classes = {tuple(a): n for a, n in case["classes"]}
        t, p, s, rows = counts_of(classes)
        doubles = {a: n for a, n in classes.items() if len(a) == 2}
        assert (t, p, s) == (6, 20, 36) and rows == [6] * 6, case
        assert tuple(classes[(a,)] for a in MARKS) == GROUPS and sum(doubles.values()) == 8
        assert len(classes) == 7 + len(doubles) and partner_inventory(classes, 2 * EDGES)
        seen.add(orbit(doubles))
        leaves(classes, system(classes, EDGES), case["tree"], tally)
    assert seen == orbits and len(data["excluded"]) == len(orbits)
    print("(6, 20, 36) at 132 edges: all 352 double configurations, in 21 classes,",
          "are refuted by", tally["leaves"], "certificates after", tally["alternatives"],
          "alternatives and", tally["splits"], "integer splits")
    seen = set()
    for case in data["feasible"]:
        classes, counts = decode(case)
        silent = {tuple(a) for a in case["silent"]}
        assert case["edges"] == EDGES and partner_inventory(classes, 2 * EDGES), case
        assert satisfies(classes, EDGES, counts) and silent <= set(classes), case
        for label in classes:
            if label:
                coefficients, relation, rhs = alternative(classes, label, label in silent)
                assert sum(c * counts.get(p, 0) for p, c in coefficients.items()) >= rhs, case
        seen.add(counts_of(classes)[:3])
    assert seen == REMAINING - {(6, 20, 36)}
    print("the other", len(seen), "triples keep integer counts with one case at every class")


if __name__ == "__main__":
    main()
