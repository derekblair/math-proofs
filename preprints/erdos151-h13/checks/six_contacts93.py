"""Enumerate double graphs with actual gains, then the placement gains."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from good_six import families, MARKS


def compatible(labels):
    edges = [(i, j) for i, j in combinations(range(8), 2)
             if set(labels[i]).isdisjoint(labels[j])]
    adj = [0]*8

    def visit(k):
        if k == len(edges):
            yield tuple(adj)
            return
        i, j = edges[k]
        yield from visit(k+1)
        if not adj[i] & adj[j]:
            adj[i] ^= 1 << j
            adj[j] ^= 1 << i
            yield from visit(k+1)
            adj[i] ^= 1 << j
            adj[j] ^= 1 << i

    yield from visit(0)


def reverse():
    # Sweeping the nine pairs gives r >= 9+p. Reverse the loss sum
    # on all vertices except the four marks, then charge the blanks.
    for p in (0, 1):
        assert 9*12-1+p == 107+p
        assert 35-(10+10-p+5+1) == 9+p
        for d, c in enumerate((61, 53, 46, 40), 4):
            loss = 7-d
            choose = loss*(loss-1)//2
            assert c+7*d-(84+p) == 5-p-loss+choose
            assert loss-3*choose <= 1 and loss**2+choose >= 4*loss-3
        cap = 12+7*(19-2*p)-23*(5-p)-(17-2*p)
        assert cap == 13+11*p < 4*(9+p)-15


def survivors():
    counts = Counter()
    for ix, (labels, good, weight) in enumerate(families(), 1):
        rows = [{i for i, pair in enumerate(labels) if a in pair} for a in MARKS]
        six = [a for a in MARKS if len(rows[a]) == 2]
        bound = []
        for a in six:
            orders = [30-len(rows[a] | rows[b]) for b in MARKS if b != a]
            assert set(orders) <= {24, 25, 26, 27}
            assert (a in good) == (24 not in orders)
            assert orders.count(27) <= 1
            written = sum({24: 0, 25: 1, 26: 2, 27: 1}[n] for n in orders)-3
            placed = 7-orders.count(27)
            final = 7+orders.count(27)
            bound.append((rows[a], (2 if a in good else 0, written, placed, final)))
        line = [0]*5
        for adj in compatible(labels):
            line[0] += 1
            for i in range(4):
                if not all(sum(adj[j].bit_count() for j in row) >= limits[i]
                           for row, limits in bound):
                    break
                line[i+1] += 1
            else:
                yield ix, labels, adj
        print(ix, weight, *line)
        counts.update({i: weight*x for i, x in enumerate(line)})
    print('labelled', *(counts[i] for i in range(5)))
    assert counts[0] == 19271400 and counts[1] == 16939635
    assert counts[3] == 141300 and counts[4] == 2880


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    reverse()
    assert Counter(i for i, _, _ in survivors()) == {7: 8, 9: 8}
