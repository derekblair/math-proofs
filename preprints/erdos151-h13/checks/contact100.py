"""Independent domination in every triangle-free extension of base34.

Run the covering recursion of RamseyContact100 and check it independently
by increasing enumeration of all independent subsets of the reference.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor129 import FAMILY, stored


def main():
    g = stored('34', 'base34')
    vertices = range(34)
    full = (1 << 34) - 1
    assert len(g) == 34 and all(0 <= row <= full for row in g)
    assert sum(map(int.bit_count, g)) == 258
    for i in vertices:
        assert not g[i] >> i & 1
        for j in vertices:
            if g[i] >> j & 1:
                assert g[j] >> i & 1 and not g[i] & g[j]
    reach = tuple(sum(1 << j for j in vertices if i == j or not g[i] & g[j])
                  for i in vertices)
    assert reach == stored('Contact100', 'masks')
    additions = [(i, j) for i, j in combinations(vertices, 2)
                 if not g[i] >> j & 1 and reach[i] >> j & 1]
    assert len(additions) == 13
    print('closed masks', len(reach), 'possible extra edges', len(additions))

    calls = Counter()

    def reject(depth, covered, blocked):
        calls[depth] += 1
        assert covered != full
        if depth < 6:
            target = (covered ^ full).bit_length() - 1
            for x in vertices:
                if reach[x] >> target & 1 and not blocked >> x & 1:
                    reject(depth+1, covered | reach[x], blocked | g[x])

    reject(0, 0, 0)
    levels = [calls[d] for d in range(7)]
    assert levels == [1, 9, 54, 266, 1004, 3143, 8833]
    print('target recursion by depth', levels)

    totals, best, witnesses = Counter(), Counter(), []

    def independent(chosen, available):
        # Recompute coverage from the selected indices, with no pivot.
        covered = 0
        for i in chosen:
            covered |= reach[i]
        n = len(chosen)
        totals[n] += 1
        best[n] = max(best[n], covered.bit_count())
        if n == 7:
            # Require independence even under all possible additions
            # and domination using only reference edges.
            if all(not reach[i] >> j & 1 for i, j in combinations(chosen, 2)):
                if all(j in chosen or any(g[i] >> j & 1 for i in chosen) for j in vertices):
                    witnesses.append(chosen)
            return
        while available:
            bit = available & -available
            available ^= bit
            i = bit.bit_length() - 1
            independent(chosen + (i,), available & ~g[i])

    independent((), full)
    counts = [totals[n] for n in range(8)]
    sizes = [best[n] for n in range(8)]
    assert counts == [1, 34, 432, 2710, 9335, 18408, 20638, 12192]
    assert sizes == [0, 10, 18, 25, 30, 31, 33, 34]
    print('independent sets by size', counts)
    print('largest relaxed coverage', sizes)
    lean = (FAMILY / 'RamseyContact100.lean').read_text()
    raw = re.search(r'def seven : Finset V := \{([0-9, ]+)\}', lean).group(1)
    seven = tuple(map(int, raw.split(',')))
    assert len(witnesses) == 10 and seven in witnesses
    print('persistent independent dominating sevens', len(witnesses), 'Lean witness', seven)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
