"""Generate selected groups of (7,19,37) with the ordinary leaf and cover checks.

Run python3 -IB gen_seven.py OUTPUT_DIRECTORY. The input is in representative
order for this slice only. Each group fixes a row of length seven and the
multiset of labels with at least three marks. All other rows have length six.
"""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_cover as cover
import gen_leaves as leaves


def main(target):
    target.mkdir(parents=True, exist_ok=True)
    counts = (7, 19, 37)
    data = json.loads((HERE / "seven_groups.json").read_text())
    items = [leaves.build(entry, counts) for entry in data]
    assert len(items) <= cover.PER
    assert not any(k == ("total",) and not neg for _, _, es in items for k, neg, _ in es)
    name = "RamseyBase131T3M000"
    leaves.emit_module(target / f"{name}.lean", name, 3, 0, items, f" {counts}")
    print(name, len(items), "representatives,", sum(len(es) for _, _, es in items), "rows")
    for j in (2, 5):
        v = cover.sorted_vectors(19)[j]
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data) if tuple(g) == v]
        patterns = [[(0, 1, 2)] * 2]
        if j == 5:
            patterns.append([(0, 1, 2, 3)])
        cases = [([6 + (a == i) for a in cover.MARKS], ts) for ts in patterns for i in cover.MARKS]
        text, n = cover.module(3, j, v, reps, cases=cases, counts=counts)
        name = f"RamseyCover131T3V{j:02d}"
        (target / f"{name}.lean").write_text(text)
        print(name, len(cases), "groups,", n, "profiles")


def batch(target, filename, first_module, tag, patterns):
    """Share representatives among all requested patterns at each vector."""
    counts = (7, 19, 37)
    data = json.loads((HERE / filename).read_text())
    items = [leaves.build(entry, counts) for entry in data]
    assert not any(k == ("total",) and not neg for _, _, es in items for k, neg, _ in es)
    # Keep the original slice in module zero.
    for offset in range(0, len(items), cover.PER):
        start = first_module * cover.PER + offset
        name = f"RamseyBase131T3M{start // cover.PER:03d}"
        part = items[offset:offset + cover.PER]
        leaves.emit_module(target / f"{name}.lean", name, 3, start, part, f" {counts}")
        print(name, len(part), "representatives,", sum(len(es) for _, _, es in part), "rows")
    for j, v in enumerate(cover.sorted_vectors(19)):
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, first_module * cover.PER) if tuple(g) == v]
        if reps:
            cases = [([6 + (a == i) for a in cover.MARKS], ts)
                     for ts in patterns(j) for i in cover.MARKS]
            text, n = cover.module(3, j, v, reps, cases=cases, counts=counts, suffix="_" + tag.lower())
            name = f"RamseyCover131T3V{j:02d}{tag}"
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "ordered profiles")


def repeated_placements(target):
    """At 433333 the size-four mark either lies in the repeated triple or outside it."""
    from itertools import combinations

    v = next(iter(cover.sorted_vectors(19)))
    for filename, first, inside in [("seven_repeated.json", 19, True),
                                    ("seven_shifted.json", 27, False)]:
        data = json.loads((HERE / filename).read_text())
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, first * cover.PER)
                if tuple(g) == v]
        for triple in combinations(cover.MARKS, 3):
            if (0 in triple) != inside or triple in [(0, 1, 2), (1, 2, 3)]:
                continue
            tag = f"Repeat{cover.mask(triple):02d}"
            cases = [([6 + (a == i) for a in cover.MARKS], [triple] * 2) for i in cover.MARKS]
            text, n = cover.module(3, 0, v, reps, cases=cases, counts=(7, 19, 37),
                                   suffix="_" + tag.lower())
            name = "RamseyCover131T3V00" + tag
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "ordered profiles")


def other_intersections(target):
    """Reuse the overlap leaves when the new masks are equivalent under equal sizes."""
    data = json.loads((HERE / "seven_overlap.json").read_text())
    for j, v in enumerate(cover.sorted_vectors(19)):
        if j < 2:
            continue
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, 11 * cover.PER)
                if tuple(g) == v]
        seconds = [(2, 3, 4)]
        if j == 2:
            seconds.append((0, 3, 5))
        cases = [([6 + (a == i) for a in cover.MARKS], ts)
                 for t in seconds for ts in [[(0, 1, 2), t], [t, (0, 1, 2)]] for i in cover.MARKS]
        text, n = cover.module(3, j, v, reps, cases=cases, counts=(7, 19, 37), suffix="_other")
        name = f"RamseyCover131T3V{j:02d}Other"
        (target / f"{name}.lean").write_text(text)
        print(name, len(cases), "groups,", n, "ordered profiles")


def anchor_placements(target):
    """Complete the pairs containing mask 7 at the five vectors starting with 44."""
    from itertools import combinations

    anchor = (0, 1, 2)

    def orders(seconds):
        return [pair for t in combinations(cover.MARKS, 3) if cover.mask(t) in seconds
                for pair in ([anchor, t], [t, anchor])]

    # Equal private sizes allow a permutation to carry some pairs to older leaves.
    sources = {11: ("distinct", 1), 25: ("overlap", 11),
               35: ("last", 21), 41: ("outer", 48)}
    fresh = {}
    for j, v in enumerate(cover.sorted_vectors(19)):
        if not j:
            continue
        pending = set(map(cover.mask, combinations(cover.MARKS, 3))) - {7, 11, 25, 28, 35, 41, 56}
        for m, (label, first) in sources.items():
            other = tuple(a for a in cover.MARKS if m & (1 << a))
            seconds = set()
            for f in cover.PERMS:
                if tuple(v[a] for a in f) == v:
                    x, y = (cover.mask(f[a] for a in t) for t in (anchor, other))
                    if 7 in (x, y):
                        seconds.add(y if x == 7 else x)
            seconds &= pending
            if not seconds:
                continue
            pending -= seconds
            data = json.loads((HERE / f"seven_{label}.json").read_text())
            reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, first * cover.PER)
                    if tuple(g) == v]
            cases = [([6 + (a == i) for a in cover.MARKS], ts)
                     for ts in orders(seconds) for i in cover.MARKS]
            tag = f"Reuse{m}"
            text, n = cover.module(3, j, v, reps, cases=cases, counts=(7, 19, 37),
                                   suffix="_" + tag.lower())
            name = f"RamseyCover131T3V{j:02d}{tag}"
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "ordered profiles")
        fresh[j] = orders(pending)
    batch(target, "seven_anchor.json", 65, "Anchor", fresh.__getitem__)


def twin_placements(target):
    """Complete repeated triples by the multiset of private sizes on their marks."""
    from itertools import combinations

    def signature(v, t):
        return sorted(v[a] for a in t)

    fresh = {}
    for j, v in enumerate(cover.sorted_vectors(19)):
        if not j:
            continue
        pending = [t for t in combinations(cover.MARKS, 3) if cover.mask(t) not in (7, 35, 56)]
        # The leaves for 7 lie in different batches at different vectors.
        source = {1: ("repeated", 19), 2: ("groups", 0), 3: ("equal_quad", 5),
                  4: ("equal_quad", 5), 5: ("groups", 0)}
        for tag, (label, first), masks in [("First", source[j], (7,)), ("Ends", ("sixth", 87), (35, 56))]:
            signatures = [signature(v, t) for t in combinations(cover.MARKS, 3) if cover.mask(t) in masks]
            triples = [t for t in pending if signature(v, t) in signatures]
            pending = [t for t in pending if t not in triples]
            if not triples:
                continue
            data = json.loads((HERE / f"seven_{label}.json").read_text())
            reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, first * cover.PER)
                    if tuple(g) == v]
            cases = [([6 + (a == i) for a in cover.MARKS], [t, t])
                     for t in triples for i in cover.MARKS]
            text, n = cover.module(3, j, v, reps, cases=cases, counts=(7, 19, 37),
                                   suffix="_" + tag.lower())
            name = f"RamseyCover131T3V{j:02d}{tag}"
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "ordered profiles")
        fresh[j] = [[t, t] for t in pending]
    batch(target, "seven_twins.json", 109, "Twins", fresh.__getitem__)


def emit_leaves(target, data, first, counts):
    for offset in range(0, len(data), cover.PER):
        start = first + offset
        part = [leaves.build(e, counts) for e in data[offset:offset + cover.PER]]
        rows = [row for _, _, es in part for leaf in (es[1:] if isinstance(es, tuple) else [es])
                for row in leaf]
        assert not any(k == ("total",) and not neg for k, neg, _ in rows)
        name = f"RamseyBase131T3M{start // cover.PER:03d}"
        leaves.emit_module(target / f"{name}.lean", name, 3, start, part, f" {counts}")
        print(name, len(part), "representatives,", len(rows), "rows")


def quadruples(target):
    """One certificate per orbit, with a separate match for each placement."""
    from itertools import combinations

    counts = (7, 19, 37)
    data = json.loads((HERE / "seven_fours.json").read_text())
    first = 132 * cover.PER
    emit_leaves(target, data, first, counts)

    def signature(v, t):
        return sorted(v[i] for i in t)

    for j, v in enumerate(cover.sorted_vectors(19)):
        for t in combinations(cover.MARKS, 4):
            m = cover.mask(t)
            if j and m == 15:
                continue
            sig = signature(v, t)
            if j and sig == signature(v, range(4)):
                # Reuse the representatives of mask 15.
                label, base = ("quad", 41) if j == 1 else ("equal_quad", 5)
                source = json.loads((HERE / f"seven_{label}.json").read_text())
                offset = base * cover.PER
            else:
                source, offset = data, first
            reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(source, offset)
                    if tuple(g) == v and (source is not data or
                        any(len(u) == 4 and signature(v, u) == sig for u in labs))]
            cases = [([6 + (a == i) for a in cover.MARKS], [t]) for i in cover.MARKS]
            text, n = cover.module(3, j, v, reps, cases=cases, counts=counts, suffix=f"_four{m}")
            name = f"RamseyCover131T3V{j:02d}Four{m}"
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "ordered profiles")


def equivalent_pairs(target):
    """Transport the anchor certificates along permutations preserving private sizes."""
    from itertools import combinations

    sources = [("distinct", 1), ("overlap", 11), ("last", 21), ("disjoint", 29),
               ("outer", 48), ("middle", 62), ("anchor", 65)]
    triples = sorted(combinations(cover.MARKS, 3), key=cover.mask)
    for j, v in enumerate(cover.sorted_vectors(19)):
        if j not in (1, 4, 5):
            continue
        perms = [f for f in cover.PERMS if all(v[f[a]] == v[a] for a in cover.MARKS)]

        def orbit(pair):
            return min(tuple(sorted(cover.mask([f[a] for a in t]) for t in pair)) for f in perms)

        pending = [pair for pair in combinations(triples[1:], 2) if orbit(pair)[0] == 7]
        for label, first in sources:
            data = json.loads((HERE / f"seven_{label}.json").read_text())
            reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, first * cover.PER)
                    if tuple(g) == v]
            seen = {orbit([t for t in labs if len(t) == 3]) for _, labs, _ in reps}
            pairs = [pair for pair in pending if orbit(pair) in seen]
            pending = [pair for pair in pending if pair not in pairs]
            if not pairs:
                continue
            tag = "Move" + label.title()
            cases = [([6 + (a == i) for a in cover.MARKS], pair)
                     for pair in pairs for i in cover.MARKS]
            text, n = cover.module(3, j, v, reps, cases=cases, counts=(7, 19, 37),
                                   suffix="_" + tag.lower())
            name = f"RamseyCover131T3V{j:02d}{tag}"
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "profiles")
        assert not pending


def pair_orbits(target, j, label, start, selected=None):
    """Group increasing pairs by permutations preserving the private sizes."""
    from itertools import combinations

    counts = (7, 19, 37)
    data = json.loads((HERE / f"seven_{label}.json").read_text())
    if label == "remaining":
        vector = cover.sorted_vectors(19)[j]
        data = [entry for entry in data if tuple(entry[0]) == vector]
    first = start * cover.PER
    emit_leaves(target, data, first, counts)
    v = cover.sorted_vectors(19)[j]
    perms = [f for f in cover.PERMS if tuple(v[a] for a in f) == v]

    def orbit(pair):
        return min(tuple(sorted(cover.mask([f[a] for a in t]) for t in pair)) for f in perms)

    triples = sorted(combinations(cover.MARKS, 3), key=cover.mask)
    groups = {}
    for pair in combinations(triples, 2):
        key = orbit(pair)
        if key[0] != 7 and (selected is None or key in selected):
            groups.setdefault(key, []).append(pair)
    if label == "remaining" and j == 1:
        for key in [(13, 14), (13, 21), (28, 35)]:
            del groups[key]
    for (x, y), pairs in groups.items():
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, first)
                if tuple(g) == v and orbit([t for t in labs if len(t) == 3]) == (x, y)]
        cases = [([6 + (a == i) for a in cover.MARKS], pair)
                 for pair in pairs for i in cover.MARKS]
        text, n = cover.module(3, j, v, reps, cases=cases, counts=counts, suffix=f"_{label}{x}_{y}")
        name = f"RamseyCover131T3V{j:02d}{label.title()}{x}And{y}"
        (target / f"{name}.lean").write_text(text)
        print(name, len(cases), "groups,", n, "profiles")


def long_orbits(target):
    """At 433333 transport the long mark together with the two triples."""
    from itertools import combinations

    counts = (7, 19, 37)
    data = json.loads((HERE / "seven_long.json").read_text())
    first = 333 * cover.PER
    emit_leaves(target, data, first, counts)
    v = cover.sorted_vectors(19)[0]
    triples = {cover.mask(t): t for t in combinations(cover.MARKS, 3)}
    perms = [f for f in cover.PERMS if f[0] == 0]
    used = set()
    for i, x, y in [(2, 7, 11), (4, 7, 11), (0, 7, 14), (3, 7, 14), (4, 7, 14),
                    (3, 7, 26), (5, 7, 26), (0, 14, 22), (3, 14, 22), (5, 14, 22)]:
        orbit = {(f[i], *sorted(cover.mask(f[a] for a in triples[m]) for m in (x, y)))
                 for f in perms}
        assert not used.intersection(orbit)
        used.update(orbit)
        reps = []
        for k, (g, labs, leaf) in enumerate(data, first):
            assert tuple(g) == v
            long = next(a for a in cover.MARKS if v[a] + sum(a in t for t in labs) == 7)
            if (long, *sorted(cover.mask(t) for t in labs if len(t) == 3)) in orbit:
                reps.append((k, labs, leaf))
        cases = [([6 + (a == j) for a in cover.MARKS], [triples[b], triples[c]])
                 for j, b, c in sorted(orbit)]
        text, n = cover.module(3, 0, v, reps, cases=cases, counts=counts,
                               suffix=f"_long{i}_{x}_{y}")
        name = f"RamseyCover131T3V00Long{i}Pair{x}And{y}"
        (target / f"{name}.lean").write_text(text)
        print(name, len(cases), "groups,", n, "profiles")


def final_orbits(target):
    """Keep precisely the 105 contact representatives as explicit hypotheses."""
    from itertools import combinations

    counts = (7, 19, 37)
    v = cover.sorted_vectors(19)[0]
    data = [e for e in json.loads((HERE / "seven_remaining.json").read_text()) if tuple(e[0]) == v]
    plain = [e for e in data if "contacts" not in e[2]]
    pending = [e for e in data if "contacts" in e[2]]
    assert (len(plain), len(pending)) == (318, 105)
    first = 773 * cover.PER
    emit_leaves(target, plain, first, counts)
    lines = ["import MathProofs.Erdos151.RamseyCountMatch", "", "namespace Erdos151", "",
             "/-- Unresolved representatives at 433333, in contact-tree order. -/",
             "structure Cnt.ContactCases : Prop where"]
    for i, (_, labs, _) in enumerate(pending, first + len(plain)):
        entries = cover.sparse(7, v, labs)
        row = ", ".join(f"({m}, {c})" for m, c in entries.items())
        lines.append(f"  case{i} : Cnt.Dead 262 [{row}]")
    lines += ["", "end Erdos151", ""]
    (target / "RamseySevenPending.lean").write_text("\n".join(lines))
    triples = {cover.mask(t): t for t in combinations(cover.MARKS, 3)}
    perms = [f for f in cover.PERMS if f[0] == 0]
    groups = {}
    for k, (_, labs, tree) in enumerate(plain + pending, first):
        i = next(a for a in cover.MARKS if v[a] + sum(a in t for t in labs) == 7)
        orbit = frozenset((f[i], *sorted(cover.mask(f[a] for a in t) for t in labs if len(t) == 3))
                          for f in perms)
        groups.setdefault(orbit, []).append((k, labs, tree))
    assert len(groups) == 16 and sum(map(len, groups)) == 600
    for orbit, reps in groups.items():
        i, x, y = min(orbit)
        cases = [([6 + (a == j) for a in cover.MARKS], [triples[b], triples[c]])
                 for j, b, c in sorted(orbit)]
        text, n = cover.module(3, 0, v, reps, cases=cases, counts=counts,
                               suffix=f"_final{i}_{x}_{y}", conditional=True)
        name = f"RamseyCover131T3V00Final{i}Pair{x}And{y}"
        (target / f"{name}.lean").write_text(text)
        print(name, len(cases), "groups,", n, "profiles")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
    labels = [(0, 1, 2), (0, 1, 3)]
    batch(Path(sys.argv[1]), "seven_distinct.json", 1, "Distinct", lambda j: [labels, labels[::-1]])
    quad = [(0, 1, 2, 3)]
    batch(Path(sys.argv[1]), "seven_equal_quad.json", 5, "EqualQuad",
          lambda j: [quad] if j == 2 else [quad, [(0, 1, 2)] * 2])
    overlap = [(0, 1, 2), (0, 3, 4)]
    batch(Path(sys.argv[1]), "seven_overlap.json", 11, "Overlap",
          lambda j: [overlap, overlap[::-1]])
    batch(Path(sys.argv[1]), "seven_repeated.json", 19, "Repeated",
          lambda j: [[(0, 1, 2)] * 2])
    last = [(0, 1, 2), (0, 1, 5)]
    batch(Path(sys.argv[1]), "seven_last.json", 21, "Last",
          lambda j: [last, last[::-1]])
    batch(Path(sys.argv[1]), "seven_shifted.json", 27, "Shifted",
          lambda j: [[(1, 2, 3), (1, 2, 3)]])
    batch(Path(sys.argv[1]), "seven_disjoint.json", 29, "Disjoint",
          lambda j: [[(0, 1, 2), (3, 4, 5)], [(3, 4, 5), (0, 1, 2)]])
    batch(Path(sys.argv[1]), "seven_quad.json", 41, "Quad",
          lambda j: [[(0, 1, 2, 3)]])
    batch(Path(sys.argv[1]), "seven_outer.json", 48, "Outer",
          lambda j: [[(0, 1, 2), (0, 3, 5)], [(0, 3, 5), (0, 1, 2)]])
    batch(Path(sys.argv[1]), "seven_middle.json", 62, "Middle",
          lambda j: [[(0, 1, 2), (2, 3, 4)], [(2, 3, 4), (0, 1, 2)]])
    repeated_placements(Path(sys.argv[1]))
    other_intersections(Path(sys.argv[1]))
    anchor_placements(Path(sys.argv[1]))
    batch(Path(sys.argv[1]), "seven_sixth.json", 87, "Sixth",
          lambda j: [[t, t] for t in [(0, 1, 5), (3, 4, 5)]])
    twin_placements(Path(sys.argv[1]))
    quadruples(Path(sys.argv[1]))
    equivalent_pairs(Path(sys.argv[1]))
    pair_orbits(Path(sys.argv[1]), 5, "zero", 263)
    pair_orbits(Path(sys.argv[1]), 4, "one", 285)
    pair_orbits(Path(sys.argv[1]), 1, "three", 325, {(13, 14), (13, 21), (28, 35)})
    long_orbits(Path(sys.argv[1]))
    pair_orbits(Path(sys.argv[1]), 3, "tail", 345)
    pair_orbits(Path(sys.argv[1]), 2, "remaining", 457)
    pair_orbits(Path(sys.argv[1]), 1, "remaining", 608)
    final_orbits(Path(sys.argv[1]))
