"""A second layer of tight deletions, now at independence cap seven."""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, vertices
from tight_catalogue import catalogue, cuts, SLOPES

# Below order 19, only the two entries at 17 and 18 are needed.
SIX = (0,) * 17 + (24, 30, 36, 43, 50, 57, 66)
# In each row, exclude all graphs through e edges, with slope a.
LINES = ((25, 64, 4), (26, 72, 8), (27, 82, 10), (28, 92, 13), (29, 101, 17))


def avoiding(rows, tests, n):
    """For every row return the bitset of test sets disjoint from it."""
    full = (1 << len(tests)) - 1
    avoid = [full ^ sum(1 << i for i, s in enumerate(tests) if s >> x & 1)
             for x in range(n)]
    for row in rows:
        mask = full
        for x in vertices(row):
            mask &= avoid[x]
        yield mask


def maximal(graph, row):
    closed = row
    for x in vertices(row):
        closed |= graph[x]
    return closed == (1 << len(graph)) - 1


def possible(graph, degree, budget, *, enlarge):
    """Relax the extension by ignoring final degrees and using an upper budget.

    For each j in [2,degree], no independent (8-j)-set can miss j rows.
    In the optional first pass enlarge each row to a maximal independent set
    of the core and drop the budget. Repetitions are allowed in both passes.
    """
    n = len(graph)
    sets = independent_sets(graph, 6)
    rows = [m for group in sets for m in group if not enlarge or maximal(graph, m)]
    sizes = [m.bit_count() for m in rows]
    if enlarge:
        budget = 6 * degree
    missed = [list(avoiding(rows, sets[8-j], n)) for j in range(2, degree+1)]
    reverse = list(avoiding(sets[6], rows, n))

    @lru_cache(None)
    def compatible(i):
        # All rows from i onward which together with i meet every six-set.
        pool = ((1 << len(rows)) - 1) ^ ((1 << i) - 1)
        for x in vertices(missed[0][i]):
            pool &= ~reverse[x]
            if not pool:
                break
        return pool

    def visit(pool, left, spare, previous):
        # previous[j-3][r-1] records (8-j)-sets missing at least r rows.
        used = degree - left
        for i in vertices(pool):
            if left * sizes[i] > spare:
                break
            if any(previous[j-3][-1] & missed[j-2][i] for j in range(3, used+2)):
                continue
            if left == 1:
                return True
            onward = pool & compatible(i)
            if not onward or sizes[(onward & -onward).bit_length()-1] * (left-1) > spare - sizes[i]:
                continue
            updated = []
            for old, table in zip(previous, missed[1:]):
                mask = table[i]
                updated.append([old[0] | mask] + [a | (b & mask) for a, b in zip(old[1:], old)])
            if visit(onward, left - 1, spare - sizes[i], updated):
                return True
        return False

    return visit((1 << len(rows)) - 1, degree, budget, [[0]*(j-1) for j in range(3, degree+1)])


def main():
    for n, e, slope in LINES:
        for d, q, b in cuts(n, e, 7, SIX, slope):
            family = catalogue(q, b, SLOPES[q, b])
            total = e - d - b
            budget_checks = 0
            for g in family:
                if n == 25 or possible(g, d, total, enlarge=True):
                    budget_checks += 1
                    assert not possible(g, d, total, enlarge=False), (n, e, d, q, b, g)
            print(n, e, 'cut', d, q, b, 'cores', len(family), 'budget checks', budget_checks, flush=True)
        print('cap seven, order', n, 'floor', e+1, flush=True)


if __name__ == '__main__':
    main()
