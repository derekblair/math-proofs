"""Local degree test for the five doubles. No outsider degrees are used.

Enumerate all choices of edges on disjoint labels and all degree vectors
between two and seven. Use only the first minimum as a deletion root.
Passing these necessary tests does not assert a graph exists.
"""
from collections import Counter
from itertools import combinations, product
import sys


def run():
    ids = range(5)
    labels = list(map(frozenset, combinations(range(4), 2)))
    counts = Counter()
    minimum = {}
    price = Counter()
    for pairs in combinations(labels, 5):
        possible = [(a, b) for a, b in combinations(ids, 2) if pairs[a].isdisjoint(pairs[b])]
        assert len(possible) == 2
        for k in range(3):
            for edges in combinations(possible, k):
                # Cache the survivors and the minimum losses for each root.
                rows = []
                for x in ids:
                    keep = {y for y in ids if y != x and (min(x, y), max(x, y)) not in edges}
                    shared = {y for y in ids if y != x and pairs[x] & pairs[y]}
                    assert shared <= keep and 3 <= len(shared) <= len(keep) <= 4
                    assert all(pairs[y] - pairs[x] for y in keep)
                    rows.append((keep, shared))
                for ds in product(range(2, 8), repeat=5):
                    counts['all'] += 1
                    x = min(ids, key=ds.__getitem__)
                    d, total = ds[x], sum(ds)
                    keep, shared = rows[x]
                    if d <= 4:
                        # Upper bounds on actual degrees after the deletion.
                        post = {y: ds[y] - int(y in shared) for y in keep}
                        if any(26 - d - deg - 1 > 17 for deg in post.values()):
                            continue
                        counts['order'] += 1
                        fours = {y for y in keep if post[y] == 4}
                        if d == 4 and len(fours) > 2:
                            # Negative control. Counting sharing doubles alone
                            # would allow an independent C of sum below 25.
                            if not k and total < 25 and len(fours & shared) <= 2:
                                counts['missed'] += 1
                                assert sorted(ds) == [4, 4, 5, 5, 6]
                            continue
                        counts['separated'] += 1
                        assert total >= 21 + len(keep)
                    counts['pass'] += 1
                    minimum[k] = min(minimum.get(k, total), total)
                    # Even at k=2 use only that t=5 forces independence.
                    for t in range(5 if k else 6):
                        assert total >= 20 + t
                        # Maximize r+l from r+l+D+t <= 45, set g=1,
                        # and charge just ten for u+v+E+2h.
                        high = 92 + (45 - total - t) + 2*t + 1 - 10
                        assert high <= 108
                        price[t] = max(price[t], high)
    keys = ('all', 'order', 'separated', 'pass', 'missed')
    values = [counts[key] for key in keys]
    assert values == [186624, 14664, 13968, 19800, 36]
    assert minimum == {0: 25, 1: 24, 2: 24}
    tops = [price[t] for t in range(6)]
    assert tops == [104, 105, 106, 107, 108, 108]
    print('degree cases, low minima after order and separation, all passes, negative control', *values)
    print('minimum degree sums at 0,1,2 internal edges', *(minimum[k] for k in range(3)))
    print('nine-price upper bounds at 0 through 5 contacts', *tops)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB separation111.py')
    run()
