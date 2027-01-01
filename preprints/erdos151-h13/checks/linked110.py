"""Degree sum on five doubles and the upper price on nine pairs.

Test the local implications of the deletion and separation bounds.
The arithmetic count does not enumerate realizable 27-vertex graphs.
"""
from collections import Counter
from itertools import combinations, product
import sys


def degree_sums():
    labels = [frozenset(p) for p in combinations(range(4), 2)]
    counts = Counter()
    tight = Counter()
    for pairs in combinations(labels, 5):
        sharing = [[j for j in range(5) if i != j and pairs[i] & pairs[j]]
                   for i in range(5)]
        assert sorted(map(len, sharing)) == [3, 3, 3, 3, 4]
        for ds in product(range(2, 8), repeat=5):
            counts['start'] += 1
            # Closed deletion at a pair that shares at least one mark.
            if any(27 - 2 - ds[i] - ds[j] + len(pairs[i] & pairs[j]) > 17
                   for i in range(5) for j in sharing[i] if i < j):
                continue
            counts['pairs'] += 1
            if sum(ds) < 24:
                assert sorted(ds) == [4, 4, 5, 5, 5]
                counts['short'] += 1
            # After deleting i every sharing five becomes a four in
            # a cut on 22 vertices. Count their surviving incidences
            # on the two remaining marks. Each can be used only once.
            for i, degree in enumerate(ds):
                if degree != 4:
                    continue
                users = [j for j in sharing[i] if ds[j] <= 5]
                assert all(ds[j] - len(pairs[i] & pairs[j]) == 4 for j in users)
                if any(sum(z in pairs[j] for j in users) > 1
                       for z in range(4) if z not in pairs[i]):
                    break
            else:
                counts['separate'] += 1
                assert sum(ds) >= 24
                if sum(ds) == 24:
                    tight[tuple(sorted(ds))] += 1
    assert counts == {'start': 46656, 'pairs': 5310, 'short': 12, 'separate': 4932}
    assert tight == {(3, 3, 6, 6, 6): 12, (4, 4, 5, 5, 6): 12}
    print('degree assignments, pair passes, below 24 at pairs, separation passes',
          *(counts[k] for k in ('start', 'pairs', 'short', 'separate')))
    print('sum 24 after separation, degrees and multiplicities', sorted(tight.items()))


def prices():
    # D = 10 + B + 2k, t counts neighbors of the shared double.
    # The independent case uses the obstruction of section 975.
    # No matching bound on the internal edges is imposed.
    upper = Counter()
    for t, B, k in product(range(6), range(36), range(11)):
        if 10 + B + 2*k < 24 or (t == 5 and k) or (not k and B < 15):
            continue
        room = 35 - B - 2*k - t
        if room < 0:
            continue
        assert B + 2*k >= 10 + t
        # Maximize r+l, use g <= 1 and u+v+E+2h >= 10.
        top = 92 + room + 2*t + 1 - 10
        assert top <= 108
        upper[t] = max(upper[t], top)
    assert sorted(upper.values()) == [104, 105, 106, 107, 108, 108]
    # Orders 25,26,27 with prices from sections 969-970.
    costs = [e - 172 + 9*(38 - n) for n, e in [(25, 67), (26, 77), (27, 84)]]
    need = 2*(3*costs[0] + costs[1]) + costs[2]
    assert need == 109 > max(upper.values())
    print('upper by shared degree 0 through 5, required', *(upper[t] for t in range(6)), need)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB linked110.py')
    degree_sums()
    prices()
