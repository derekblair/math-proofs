"""Cross-check the active transfer and replay the cap-seven exclusions."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets
from seven_extensions import LINES, SIX, possible
from tight_catalogue import SLOPES, catalogue, cuts


def alternative(graph, degree, budget=None):
    """Test actual subsets of the chosen rows instead of counting misses.

    Use one bit per independent core set. A row stores the sets that miss
    it. A subset of j selected rows cannot all miss the same (8-j)-set.
    """
    sets = [s for group in independent_sets(graph, 6) for s in group]
    rows = sets
    if budget is None:
        rows = [s for s in sets if all(s >> i & 1 or s & r for i, r in enumerate(graph))]
        budget = 6 * degree
    masks = [sum(1 << i for i, u in enumerate(sets) if not (u >> x & 1))
             for x in range(len(graph))]
    forbidden = {j: sum(1 << i for i, u in enumerate(sets) if u.bit_count() == 8-j)
                 for j in range(2, degree+1)}

    def avoid(row):
        mask = (1 << len(sets)) - 1
        while row:
            mask &= masks[(row & -row).bit_length()-1]
            row &= row-1
        return mask

    sizes = [r.bit_count() for r in rows]
    missed = [avoid(s) for s in rows]
    six = [m & forbidden[2] for m in missed]

    def conflict(test, selected):
        for j in range(3, len(selected)+2):
            check = test & forbidden[j]
            for group in combinations(selected, j-1):
                common = check
                for item in group:
                    common &= item
                if common:
                    return True
        return False

    # Build the pair test by bucketing consecutive groups of six-sets.
    # For each byte of the mask, intersect the candidate row sets that
    # meet every six-set in that byte. Start at the first six-set bit.
    offset = sum(s.bit_count() < 6 for s in sets)
    all_rows = (1 << len(rows)) - 1
    contains = [sum(1 << i for i, row in enumerate(rows) if row >> x & 1)
                for x in range(len(graph))]
    hits = []
    for s in sets[offset:]:
        hit = 0
        for x, pool in enumerate(contains):
            if s >> x & 1:
                hit |= pool
        hits.append(hit)

    @lru_cache(None)
    def allowed(index, byte):
        candidate = all_rows
        for j in range(8):
            if byte >> j & 1:
                candidate &= hits[8*index+j]
        return candidate

    @lru_cache(None)
    def pairs(i):
        candidates = all_rows
        bits = six[i] >> offset
        index = 0
        while bits and candidates:
            candidates &= allowed(index, bits & 255)
            bits >>= 8
            index += 1
        return candidates

    def visit(options, selected, remaining):
        slots = degree - len(selected)
        while options:
            i = (options & -options).bit_length()-1
            if sizes[i] * slots > remaining:
                break
            if not conflict(missed[i], selected):
                if slots == 1:
                    return True
                eligible = options & pairs(i)
                if eligible and visit(eligible, selected + [missed[i]], remaining - sizes[i]):
                    return True
            options &= options - 1
        return False

    return visit(all_rows, [], budget)


def arithmetic():
    # Directly compare the chosen cuts against the inequality at every size.
    for n, e, slope in LINES:
        chosen = set(cuts(n, e, 7, SIX, slope))
        for size in range(e+1):
            for d in range(8):
                q = n-1-d
                if q >= 24:
                    continue
                for b in range(SIX[q], size-d+1):
                    if (d, q, b) not in chosen:
                        assert n*(2*b+2*d*d-slope*d) > 2*size*(n-slope)
    floors = {7: {23: 46, 24: 54, **{n: e+1 for n, e, _ in LINES}}, 8: {}, 9: {}}
    for cap, n, e, a, b in ((8, 32, 101, 7, 157), (8, 33, 113, 9, 163),
                            (8, 34, 125, 14, 146), (8, 35, 136, 13, 170),
                            (8, 36, 145, 35, 10), (9, 42, 180, 12, 256),
                            (9, 43, 194, 42, 10)):
        for d in range(n-1-max(floors[cap-1]), cap+1):
            assert a*d+b <= 2*(floors[cap-1][n-1-d] + d*d)
        assert (n-a)*2*(e-1) < n*b
        floors[cap][n] = e
    for cap, n in ((7, 29), (8, 36), (9, 43)):
        assert n*cap < 2*floors[cap][n]
    cutoff = {6: 23, 7: 29, 8: 36}
    for cap, n in ((8, 35), (9, 42)):
        limit = (2*n*cap - 4*floors[cap][n]) // (cap-4)
        print(n, 'active limit', limit)
        for active in range(1, limit+1):
            take = 1 if active < 3 else 2 if active < 6 else 3
            assert n-active-4*take >= cutoff[cap-take]


def main():
    arithmetic()
    # Two rows must hit every independent six-set together. On an
    # edgeless six-set one incidence suffices, with zero it fails.
    for d in range(2, 8):
        for budget in (d-2, d-1):
            # For d-1 incidences use the empty row and d-1 distinct singletons.
            expected = budget == d-1
            graph = (0,) * 6
            assert possible(graph, d, budget, enlarge=False) == expected
            assert alternative(graph, d, budget) == expected
    for n, e, slope in LINES:
        checked = full = 0
        for d, q, b in cuts(n, e, 7, SIX, slope):
            for g in catalogue(q, b, SLOPES[q, b]):
                checked += 1
                if n == 25 or alternative(g, d):
                    full += 1
                    assert not alternative(g, d, e-d-b)
        print(n, 'checked', checked, 'budget checks', full, flush=True)


if __name__ == '__main__':
    main()
