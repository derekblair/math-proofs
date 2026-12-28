"""Cross-check forced83 by deleting individual entries of enlarged rows.

Run the earlier independent search on all 417 cores. On each survivor
use the independence number of the unused vertices for every subset of
rows. Also search the original rows directly at the exact budget.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_rows import load
from cut_replay import induced, search
from seven_extensions import possible


def costs(g):
    alpha, independent = induced(g)
    full = len(alpha)-1
    rows = [a for a in independent if all(a >> i & 1 or a & adj for i, adj in enumerate(g))]
    # Include a second copy if the two-row condition permits one.
    pairs = {a: {b for b in rows if a <= b and alpha[full & ~(a | b)] <= 5} for a in rows}

    def extend(groups, a):
        added = []
        for unused, size in groups:
            rest = unused & ~a
            if alpha[rest]+size+1 > 7:
                return None
            added.append((rest, size+1))
        return groups+added

    def valid(xs):
        groups = [(full, 0)]
        for a in xs:
            groups = extend(groups, a)
            if groups is None:
                return False
        return True

    def count(xs):
        # An entry is forced exactly when deleting it alone violates
        # the cap. Further deletions cannot restore the cap.
        return sum(not valid(xs[:i]+(a ^ (1 << j),)+xs[i+1:])
                   for i, a in enumerate(xs) for j in range(len(g)) if a >> j & 1)

    def visit(pool, xs, groups):
        if len(xs) == 7:
            yield count(xs)
            return
        for a in pool:
            next_pool = pool & pairs[a]
            if len(xs) < 6 and not next_pool:
                continue
            updated = extend(groups, a)
            if updated is not None:
                yield from visit(next_pool, xs+(a,), updated)

    return Counter(visit(set(rows), (), [(full, 0)]))


def main():
    total = Counter()
    survivors = []
    for i, g in enumerate(load(19, 38).values()):
        if not possible(g, 7, 38, enlarge=True):
            continue
        survivors.append(i)
        counts = costs(g)
        assert min(counts) > 38 and not any(search(g, 6, 7, 38))
        induced.cache_clear()
        print(i, [counts[m] for m in range(40, 43)], flush=True)
        total.update(counts)
    assert survivors == [0, 2, 5, 6, 8, 9, 10, 314, 319, 328]
    assert total == {40: 22, 41: 40, 42: 12}
    print('417 cores,', sum(total.values()), 'lists, minimum', min(total), 'exact budget survivors 0')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
