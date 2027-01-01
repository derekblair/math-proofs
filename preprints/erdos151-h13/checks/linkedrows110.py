"""Direct test of the six-mark extraction without orbit weights."""
from collections import Counter
from itertools import combinations
import sys


def extraction():
    marks = range(6)
    counts = Counter()
    for edges in combinations(combinations(marks, 2), 8):
        counts['raw'] += 1
        graph = [set() for _ in marks]
        for i, j in edges:
            graph[i].add(j)
            graph[j].add(i)
        d = list(map(len, graph))
        if min(d) < 2 or max(d) > 4:
            continue
        counts['limits'] += 1
        six = {i for i in marks if d[i] == 2}
        eight = {i for i in marks if d[i] == 4}
        good = {i for i in six if eight <= graph[i]}
        assert len(good) >= 2
        assert all(len(six & graph[i]) <= 1 for i in six)
        bad = set()
        for a in good:
            other = set(marks) - {a}
            assert sum(d[b] for b in other) == 14
            order = {b: 28 + int(b in graph[a]) - d[b] for b in other}
            price = {b: {25: 12, 26: 13, 27: 11}[n] for b, n in order.items()}
            partners = six & graph[a]
            for b in other - partners:
                assert 15 + int(b in graph[a]) == price[b] + d[b]
            if not partners:
                # Section 715 gives at most 61, but 62 suffices.
                assert sum(price.values()) == 63
                assert sum(9 - d[a] - d[b] for b in graph[a]) <= 8
                counts['unlinked'] += 1
                bad.add(a)
            else:
                b, = partners
                assert sum(price.values()) - price[b] == 49
                assert price[b] == 11
                counts['linked'] += 1
        if not bad:
            counts['left'] += 1
            assert any(i in good and j in good for i, j in edges)
    assert counts['raw'] == 6435 and counts['limits'] == 2625 and counts['left'] == 360
    assert counts['unlinked'] == 4200 and counts['linked'] == 1440
    print('raw, labelled, good rows unlinked and linked, inventories with all good rows linked',
          *(counts[k] for k in ('raw', 'limits', 'unlinked', 'linked', 'left')))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB linkedrows110.py')
    extraction()
