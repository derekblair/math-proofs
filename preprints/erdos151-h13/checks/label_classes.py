"""Edge counts between label classes that pass every class-level bound.

A configuration lists how many of the 34 residual vertices carry each set
of marks. The unknowns are the numbers of edges between two label classes,
and inside the blank class. This check reads integer witnesses from
label_classes.json and verifies in exact arithmetic that each one satisfies
all of the following necessary conditions.

* The edges number exactly e. A blank has degree at most eight, since Q has
  independence number at most eight. A vertex with label A has degree at
  most 9 - |A|.
* Adjacent vertices have disjoint labels, so only disjoint classes and the
  blank class itself can carry edges.
* For every set K of marks, the vertices with labels inside K and the marks
  of K span a triangle-free graph with independence number at most 3 + |K|.
  Its order is below Lean's cutoff and its edges meet Lean's floor. The
  labeled vertices alone have the cap min(8, 3 + |K|).
* A blank meets each group of four, and the blank contacts of a group of
  four, three or two private vertices are at least max(t, 2t - 4), t - 2
  and t - 5. Two private groups of sizes g and h have at least g + h - 5
  edges between them, one more if their pair occurs as a label. A double
  whose two groups and the blanks number at least fourteen has a blank
  neighbor.
* Every vertex has a neighbor in each row outside its own label.
* For a short row w, its five vertices have degree sum at least 38, and
  their degrees plus label sizes sum to at most the incidence total s.

Read the floor tables, cutoffs and four additional bounds used to generate
the witnesses from the mirrored Lean sources. Each witness shows only
that these counts cannot exclude its configuration. Existence of a graph
with those counts is a separate question.
"""
from itertools import combinations
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[2] / "lean" / "MathProofs" / "Erdos151"
EDGES = (SOURCE / "RamseyEdges.lean").read_text()
MARKS = range(6)


def tables():
    body = EDGES.split("def coefficients", 1)[1].split("\n\n", 1)[0]
    result = {}
    for k, rows in re.findall(r"\|\s*(\d+)\s*=>\s*\[(.*?)\]", body, re.S):
        result[int(k)] = [int(f) for f, _, _ in re.findall(r"\((\d+),(\d+),(\d+)\)", rows)]
    return result


def proved():
    pattern = (r"^theorem Thin\.\w+ \(h : Thin G S (\d+)\) \(n : S\.card = (\d+)\) : "
               r"(\d+) ≤ mass G S")
    found = {}
    # Replay the constraints at 461aa3e3a. Later bounds change the system
    # whose integer witnesses and indexed certificates we are checking.
    for name in ("RamseyFortyThreeEdges", "RamseyRegular119"):
        path = SOURCE / f"{name}.lean"
        for k, n, mass in re.findall(pattern, path.read_text(), re.M):
            found[int(k), int(n)] = max(found.get((int(k), int(n)), 0), int(mass) // 2)
    return found


CUTOFF = [int(c) for c in re.search(r"def cutoff.*?\[([\d,]+)\]", EDGES).group(1).split(",")]
TABLE = tables()
PROVED = proved()
assert CUTOFF == [1, 3, 6, 9, 14, 18, 24, 30, 37, 44]
assert PROVED == {(6, 20): 43, (7, 26): 70, (7, 27): 78, (8, 34): 119}


def floor(k, n):
    """Lean's least edge count for independence number at most k, or None at the cutoff."""
    if n >= CUTOFF[k]:
        return None
    return max(TABLE[k][n], PROVED.get((k, n), 0))


def key(a, b):
    return (a, b) if (len(a), a) <= (len(b), b) else (b, a)


def system(classes, edges, short=None):
    """Return the constraints (coefficients, relation, bound) on the edge counts.

    `classes` maps sorted tuples of marks to positive counts and `short`
    names the mark of a short row, if any. A violated cutoff is reported as
    an impossible constraint with no unknowns."""
    blanks = classes.get((), 0)
    group = {a: classes.get((a,), 0) for a in MARKS}
    pairs = [key(a, b) for a, b in combinations(classes, 2) if not set(a) & set(b)]
    if blanks > 1:
        pairs.append(((), ()))
    rows = [({p: 1 for p in pairs}, "=", edges)]
    for a in classes:
        cap = classes[a] * (8 if not a else 9 - len(a))
        degree = {p: p.count(a) for p in pairs if a in p}
        rows.append((degree, "<=", cap))
    for p in pairs:
        a, b = p
        rows.append(({p: 1}, "<=", classes[a] * (classes[b] - 1) // 2 if a == b
                     else classes[a] * classes[b]))
    for r in range(7):
        for K in combinations(MARKS, r):
            inside = [a for a in classes if set(a) <= set(K)]
            order = sum(classes[a] for a in inside)
            labels = sum(len(a) * classes[a] for a in inside)
            span = {p: 1 for p in pairs if p[0] in inside and p[1] in inside}
            for cap, size, credit in ((3 + r, order + r, labels), (min(8, 3 + r), order, 0)):
                least = floor(cap, size)
                rows.append(({}, ">=", 1) if least is None else (span, ">=", least - credit))
    for a in MARKS:
        if blanks and group[a] >= 2:
            need = {4: max(blanks, 2 * blanks - 4), 3: blanks - 2, 2: blanks - 5}[group[a]]
            rows.append(({key((), (a,)): 1}, ">=", need))
    for a, b in combinations(MARKS, 2):
        if group[a] and group[b]:
            rows.append(({key((a,), (b,)): 1}, ">=",
                         group[a] + group[b] - 5 + ((a, b) in classes)))
        if (a, b) in classes and blanks + group[a] + group[b] >= 14:
            rows.append(({key((), (a, b)): 1}, ">=", classes[a, b]))
    for a in classes:
        for c in MARKS:
            if c not in a:
                rows.append(({p: 1 for p in pairs if a in p and c in (p[1] if p[0] == a else p[0])},
                             ">=", classes[a]))
    if short is not None:
        row = {p: 1 for p in pairs if short in p[0] + p[1]}
        incidences = sum(len(a) * n for a, n in classes.items())
        rows.append((row, ">=", 38))
        rows.append((row, "<=", incidences - sum(len(a) * n for a, n in classes.items() if short in a)))
    return rows


def satisfies(classes, edges, counts, short=None):
    for coefficients, relation, bound in system(classes, edges, short):
        value = sum(c * counts.get(p, 0) for p, c in coefficients.items())
        if not {"=": value == bound, "<=": value <= bound, ">=": value >= bound}[relation]:
            return False
    return all(v >= 0 for v in counts.values())


def counts_of(classes):
    t = classes.get((), 0)
    p = sum(n for a, n in classes.items() if len(a) == 1)
    s = sum(len(a) * n for a, n in classes.items())
    rows = [sum(n for a, n in classes.items() if i in a) for i in MARKS]
    return t, p, s, rows


def partner_inventory(classes, m, skip=()):
    """`PartnerInventory L m` at the level of label counts, conjunct by conjunct.

    Here m is twice the number of edges. Rows have at most eight vertices
    because each row is independent in Q. The conjuncts named in `skip` are
    dropped. Lean proves each of them by arguments about single blanks and
    doubles."""
    t, p, s, rows = counts_of(classes)
    group = [classes.get((a,), 0) for a in MARKS]
    rich = sum(g == 4 for g in group)
    twice = sum(n for a, n in classes.items() if len(a) == 2)
    failed = {"four blanks from 132 edges": m >= 264 and t == 4 and s < 37,
              "five blanks, 23 private, contact": t == 5 and p == 23 and s < 37,
              "five blanks, 23 private, boundary": (t == 5 and p == 23
                                                    and (twice > 3 or s < 38 or m > 262)),
              "five blanks, 22 private": t == 5 and p == 22 and s < 37,
              "five blanks, at most 37 incidences": t == 5 and s <= 37 and p > 19 + min(group)}
    long_rows = (all(6 <= r and g <= 4 for r, g in zip(rows, group)) and t <= 8
                 and m + s + t <= 306 and m <= 238 + t + p and m <= 256 + t + rich)
    long = (long_rows and 312 <= m + 2 * s and 68 <= s + 2 * t + p and p <= 24
            and (t < 6 or p + t <= 28) and not (t == 5 and p == 24 and (twice or m > 262)))
    contact = (long and not (m == 238 and max(map(len, classes)) > 2)
               and not (t == 6 and (p > 21 or p > 18 + min(group)))
               and not (t == 7 and (p > 20 or p > 17 + min(group)))
               and not (t == 8 and (p > 18 or p > 15 + min(group)
                                    or (p == 18 and (twice > 2 or m > 258)))))
    boundary = (contact and not (t == 6 and p == 21 and (s < 37 or m > 262))
                and not (t == 7 and p == 20 and (twice > 2 or m > 260)))
    return (boundary and sum(classes.values()) == 34 and max(rows) <= 8
            and not (t == 6 and p == 20 and s == 36 and min(group) < 3)
            and not any(bad for name, bad in failed.items() if name not in skip))


def short_inventory(kind):
    """The four constructions of §43 with w = 0, a = 1, b = 2 and T = {1, 3, 4}."""
    long = [(i, j) for i, j in combinations(range(1, 6), 2)]
    group = [4] * 6
    labels = {"missing": [(0, 1)] + [q for q in long if q != (1, 2)],
              "fork": [(0, 1), (0, 2)] + [q for q in long if q != (1, 2)],
              "complete": [(0, 1)] + long,
              "triple": [(0, 1)] + [q for q in long if q not in ((1, 3), (1, 4))] + [(1, 3, 4)]}[kind]
    if kind == "fork":
        group[0] = 3
    if kind == "complete":
        group[1] = 3
    classes = {(a,): g for a, g in zip(MARKS, group)}
    for q in labels:
        classes[q] = classes.get(q, 0) + 1
    return classes


def decode(case):
    classes = {tuple(a): n for a, n in case["classes"]}
    counts = {key(tuple(a), tuple(b)): v for a, b, v in case["counts"]}
    return classes, counts


def main():
    data = json.loads((HERE / "label_classes.json").read_text())
    remaining = {(2, 24, 40), (3, 23, 39), (3, 24, 38), (3, 24, 39), (4, 22, 38), (4, 23, 37),
                 (4, 23, 38), (4, 24, 37), (4, 24, 38), (5, 21, 37), (5, 22, 37), (6, 20, 36)}
    seen = set()
    for case in data["long"]:
        classes, counts = decode(case)
        assert case["edges"] == 132 and partner_inventory(classes, 264), case
        assert satisfies(classes, case["edges"], counts), case
        seen.add(counts_of(classes)[:3])
    assert seen == remaining
    print("132 edges: witnesses for all", len(seen), "remaining triples")
    seen = set()
    for case in data["short"]:
        classes, counts = decode(case)
        assert classes == short_inventory(case["kind"]), case
        assert 120 <= case["edges"] <= 130 and satisfies(classes, case["edges"], counts, 0), case
        seen.add((case["kind"], case["edges"]))
    assert seen == {(k, e) for k in ("missing", "fork", "complete", "triple") for e in range(120, 131)}
    print("short rows: witnesses for all four inventories at every order 120-130")
    seen = set()
    for case in data["excluded"]:
        classes, counts = decode(case)
        m = 2 * case["edges"]
        assert not partner_inventory(classes, m) and partner_inventory(classes, m, case["skip"]), case
        assert satisfies(classes, case["edges"], counts), case
        seen.add(counts_of(classes)[:3] + (case["edges"],))
    assert seen == {(5, 23, 36, 132), (5, 23, 37, 132), (5, 22, 36, 132), (4, 24, 36, 133)}
    print("also witnesses for", len(seen), "configurations excluded only by Lean's single-vertex arguments")


if __name__ == "__main__":
    main()
