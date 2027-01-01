"""The refined alternative at a class: does it exclude a further triple?

silent_classes.py adds one alternative at a class of residual vertices with
the same label: either every member has a blank neighbor, or some member z
has none. This check refines the first case by the number v of edges between
the blanks and the class. With v blank edges some member has at most
k = floor(v / |C|) blank neighbors. For this member z the vertices with labels
inside the label of z, apart from z and its blank neighbors, have
independence number at most 2 + |label| and need Lean's floor for their
order. The removed blanks had at least one edge to z and one to each full
private group of the label. In the edge counts of label_classes.py this is

    edges(inside) >= min over 0 <= d <= k with n - 1 - d < cutoff of
                        floor(2 + |label|, n - 1 - d) + d * (1 + full groups),

where n is the number of vertices with labels inside the label. The case
d = 0 is the silent row.

hit_floor.json gives, for each of the eleven triples that remain at 132
edges, a configuration satisfying `PartnerInventory` with integer counts that
meet every row of label_classes.system and, at every class of two or more
marks, the rows of one case: the silent row when the number of blank edges
of the class allows a member without one, or the equality with a number
v >= 1 of blank edges together with the row above at k = floor(v / |C|).
Any tree of cases that splits at the alternative of a class and at integer
values follows one path for these counts, and its leaf cannot be refuted.
So the refined alternative and integer splits exclude none of the eleven
triples. Nothing here describes a graph, and Lean does not prove anything
from this file.
"""
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from label_classes import (HERE, CUTOFF, counts_of, decode, floor, key, partner_inventory,
                           satisfies, system)
from silent_classes import alternative, unknowns

EDGES = 132
REMAINING = {(2, 24, 40), (3, 23, 39), (3, 24, 38), (3, 24, 39), (4, 22, 38), (4, 23, 37),
             (4, 23, 38), (4, 24, 37), (4, 24, 38), (5, 21, 37), (5, 22, 37)}


def inside(classes, label):
    return [a for a in classes if set(a) <= set(label)]


def full_groups(classes, label):
    return sum(1 for a in label if classes.get((a,), 0) == 4)


def hit_floor(classes, label, k):
    """The least number of edges inside the label at `k` blank neighbors at most,
    or None when every number of blank neighbors at most `k` reaches the cutoff."""
    n = sum(classes[a] for a in inside(classes, label))
    cap = 2 + len(label)
    full = full_groups(classes, label)
    best = None
    for d in range(0, k + 1):
        if n - 1 - d < CUTOFF[cap]:
            value = floor(cap, n - 1 - d) + d * (1 + full)
            best = value if best is None else min(best, value)
    return best


def mass_row(classes, label):
    T = inside(classes, label)
    return {p: 1 for p in unknowns(classes) if p[0] in T and p[1] in T}


def case_rows(classes, label, case):
    """The rows of one case at a class of two or more marks.

    `case` is 'silent', or a number v >= 1 of blank edges of the class. The
    silent case needs no row on the blank edges: a member without a blank
    neighbor exists whenever the counts allow one."""
    c = classes[label]
    assert len(label) >= 2
    if case == "silent":
        return [alternative(classes, label, True)]
    v = case
    assert isinstance(v, int) and v >= 1
    value = hit_floor(classes, label, v // c)
    assert value is not None, (label, case)
    return [({key((), label): 1}, "=", v), (mass_row(classes, label), ">=", value)]


def case_possible(classes, label, case, counts):
    """Whether the case can occur at the class for these counts."""
    t, c = classes[()], classes[label]
    v = counts.get(key((), label), 0)
    if case == "silent":
        return v <= (c - 1) * t
    return v == case and case >= 1


def holds(rows, counts):
    for coefficients, relation, bound in rows:
        value = sum(c * counts.get(p, 0) for p, c in coefficients.items())
        if not {"=": value == bound, "<=": value <= bound, ">=": value >= bound}[relation]:
            return False
    return True


def check_witness(case):
    classes, counts = decode(case)
    cases = {tuple(a): v for a, v in case["cases"]}
    assert case["edges"] == EDGES and partner_inventory(classes, 2 * EDGES), case
    assert satisfies(classes, EDGES, counts), case
    assert set(cases) == {a for a in classes if len(a) >= 2}, case
    for label, v in cases.items():
        assert case_possible(classes, label, v, counts), (label, v)
        assert holds(case_rows(classes, label, v), counts), (label, v)
    return counts_of(classes)[:3]


def main():
    data = json.loads((HERE / "hit_floor.json").read_text())
    seen = set()
    for case in data["feasible"]:
        seen.add(check_witness(case))
    assert seen == REMAINING
    print("the refined alternative with the number of blank edges excludes none of the",
          len(seen), "remaining triples")


if __name__ == "__main__":
    main()
