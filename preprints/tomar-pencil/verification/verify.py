"""Independent proof computation. Read no research code, transcripts or cached objects."""

from collections import Counter
from itertools import combinations
from pathlib import Path

from emit import encode, render
from packets import grid_lookup, inventory, ordinals, partitions, placements
from spreads import candidates, compatible, four_lists, possible, projections, surviving_grids

CATALOG = Path(__file__).resolve().parents[3] / "lean/MathProofs/TomarPencil/Catalog.lean"


def verify():
    reps, known = inventory()
    grids = grid_lookup(reps, known)
    packet_counts, chart_counts = Counter(), Counter()
    entries, outcomes = [], Counter()
    filtered = seats = after_colors = 0
    for p, group in partitions(reps, known):
        ranks = ordinals(p, group, grids)
        packet_counts[len(group)] += 1
        chart_counts[len(group)] += len(ranks)
        if not possible(p):
            continue
        filtered += 1
        seats += len(ranks)
        surviving = list(surviving_grids(p, ranks, grids))
        if surviving:
            after_colors += 1
        for n, chart in surviving:
            lists = four_lists(chart)
            if compatible(sorted(lists, key=len)):
                raise ValueError(f"Survivor at {p} ordinal {n}")
            first = next(k for k in range(1, 5)
                         if any(not compatible(s) for s in combinations(lists, k)))
            outcomes[first] += 1
            entries.append(encode(p, n, lists))

    print("Packets by stabilizer", sorted(packet_counts.items()))
    print("Charts by stabilizer", sorted(chart_counts.items()))
    print("Degree and parity", filtered, seats)
    print("Four-color test", after_colors, len(entries))
    print("Least incompatible subset size", sorted(outcomes.items()))
    assert sum(packet_counts.values()) == 226694 and sum(chart_counts.values()) == 3177800
    assert (filtered, seats, after_colors, len(entries)) == (4943, 236444, 50, 322)
    return "\n".join(render(entries))


def control():
    # This fully concentrated triple lies outside the exclusion search.
    chart = [next(placements(n)) for n in (29127, 233016, 133955584)]
    # Check a concrete tuple of compatible projections without enumerating
    # every cover on the highly symmetric control.
    witnesses = [
        897228736410777002391210844069403749037128358855682499456153266340003856,
        58678324128361321768964787551853585849672120890904667977287167719251972,
        1767710256977874237908804245402704434259604811676223003514333036762368064,
        222581425844752232633063182629979542856030440645942806773441141896970248,
    ]
    used = 0
    for m, signs in zip(witnesses, [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]):
        rows = [(s, w) for s, w in candidates(chart, signs) if w & m == w]
        assert next(projections(rows), None) == m
        assert not (used & m)
        used |= m
    print("Positive projection control passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    output = verify()
    assert CATALOG.read_bytes() == output.encode(), "catalog mismatch"
    print("Catalog matches byte for byte")
    control()
