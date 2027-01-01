"""Exact scalar and row counts for long layers over a 119-edge residual.

Use only the standard library. No graph existence is inferred from a pass.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from count_triples import remains


def inventory():
    # All nonempty labels are singles or doubles by regularity.
    for t, p in product(range(9), range(25)):
        doubles = 34 - t - p
        s = p + 2 * doubles
        if doubles < 0 or not 37 <= s <= 48 or not remains(t, p, s, 238):
            continue
        # Apply the actual double caps, not just existence of some label sizes.
        if doubles > {(5, 24): 0, (5, 23): 3, (7, 20): 2, (8, 18): 2}.get((t, p), 34):
            continue
        yield t, p, s


def profiles():
    # Unordered (row length, private size) pairs. Doubles form a loopless
    # multigraph, so no mark receives more than half the double incidences.
    for rows in combinations_with_replacement(list(product(range(6, 9), range(5))), 6):
        s = sum(r for r, g in rows)
        p = sum(g for r, g in rows)
        if (s - p) % 2 or 2 * max(r - g for r, g in rows) > s - p:
            continue
        t = 34 - (s + p) // 2
        least = min(g for r, g in rows)
        if t == 5 and s <= 37 and p > 19 + least:
            continue
        if p > {6: 18, 7: 17, 8: 15}.get(t, 24) + least:
            continue
        yield (t, p, s), rows


def passes(rows, s):
    floors = {33: 109, 32: 98, 31: 89}
    for r, g in rows:
        lost = 6 + 8 * g + 9 * (r - g)
        if 125 + s - lost < floors[39 - r]:
            return False
    return True


def main():
    counts = set(inventory())
    before, after = Counter(), Counter()
    for key, rows in profiles():
        if key not in counts:
            continue
        before[key] += 1
        if passes(rows, key[2]):
            after[key] += 1
    assert set(before) == counts
    assert set(after) == {k for k in counts if k[2] >= 40} - {(7, 14, 40), (8, 12, 40)}
    assert (len(before), len(after), sum(before.values()), sum(after.values())) == (92, 73, 14412, 8330)
    for s in range(37, 49):
        keys = sorted(key for key in counts if key[2] == s)
        print(s, len(keys), sum(before[k] for k in keys), sum(after[k] for k in keys),
              "surviving blank counts", [k[0] for k in keys if after[k]])
    print("triples", len(before), len(after), "profiles", sum(before.values()), sum(after.values()))


if __name__ == "__main__":
    main()
