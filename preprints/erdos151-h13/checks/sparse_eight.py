"""Check the eight-blank exclusion by enumerating nearly complete bipartite graphs."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from count_triples import triples
from deep_tests import coefficients, nine
from mark_sums import margin


def balance():
    # Count actual four-mark supersets for all disjoint pairs of labels.
    fours = [a for a in range(64) if a.bit_count() == 4]
    pairs = 0
    for a, b in product(range(64), repeat=2):
        if a & b:
            continue
        i, j = a.bit_count(), b.bit_count()
        copies = sum((a | b) & ~u == 0 for u in fours)
        fees = i*(9-i)//2 + j*(9-j)//2
        blanks = (i == 0)+(j == 0)
        contacts = (i == 0)*j + (j == 0)*i
        weight = max(i-1, 0)*max(j-1, 0)
        assert copies + fees + contacts + (not a and not b) == 14 + weight + blanks
        pairs += 1
    assert pairs == 3**6
    # Minimum vertex contribution after subtracting 7d on both sides.
    for i in range(5):
        for d in range(5, min(8, 9-i)+1):
            assert (9-i)*comb(6-i, 2) + d*(i*(9-i)//2 - 7) >= 70 + 9*(i == 0) - 14*i
    low = coefficients(3)[8]
    net = 8*8 - 6*8 - low
    need = 34*70 - 15*(160-4*9) + 9*8 - 14*39 - net
    assert (low, net, need) == (10, 6, 40)
    # With p=18, eight vertices have a total of 21 marks and need
    # at least three doubles. The eight-blank contact bound allows two.
    assert min(sizes.count(2) for sizes in combinations_with_replacement(range(2, 5), 8)
               if sum(sizes) == 39-18) == 3
    print('ordered disjoint pairs', pairs, 'blank allowance', net, 'required weight', need)


def partitions(weight):
    for n in range(1, weight+1):
        for sizes in combinations_with_replacement((1, 2, 3), n):
            if sum(sizes) == weight:
                yield sizes


def support():
    # B is a maximum-weight neighborhood, C its complement on the support.
    # An edge within C forces each B vertex to miss at least one endpoint.
    # The cross weight would lose at least sum(B), which is too much.
    cuts = [(b, 13-b) for b in range(14) if b*(13-b) >= 40]
    assert all(2*b*c - b < 80 for b, c in cuts)
    patterns = graphs = passed = 0
    for b, c in cuts:
        if b > c:  # Once bipartite, the two sides are interchangeable.
            continue
        for x, y in product(partitions(b), partitions(c)):
            if len(x)+len(y) < 9:
                continue
            patterns += 1
            cells = [(i, j) for i in range(len(x)) for j in range(len(y))]
            # Every missing edge costs at least one. Do not assume which
            # vertices see a whole side or how many do so.
            for loss in range(b*c-40+1):
                for holes in combinations(cells, loss):
                    if b*c - sum(x[i]*y[j] for i, j in holes) < 40:
                        continue
                    graphs += 1
                    left = [0]*len(x)
                    right = [0]*len(y)
                    for i, j in cells:
                        if (i, j) not in holes:
                            left[i] |= 1 << j
                            right[j] |= 1 << i
                    if all((rows[i] & rows[j]).bit_count() <= 6-w[i]-w[j]
                           for w, rows in ((x, left), (y, right))
                           for i, j in combinations(range(len(w)), 2)):
                        passed += 1
    assert graphs > 0 and passed == 0
    print('weight patterns', patterns, 'bipartite graphs', graphs, 'passing common bounds', passed)


def remaining():
    rows = []
    for e in range(126, 131):
        old = [(t, p, s) for t, p, s in triples(e) if s >= 39 and
               margin(e, t, p, s) >= 0 and margin(e, t, p, s) + 4*t-t*t >= 0 and nine(e, t, p, s)]
        removed = sorted(p for t, p, s in old if t == 8 and s == 39)
        assert removed == list(range(13, 18 if e <= 128 else 17 if e == 129 else 13))
        rows.append((e, len(old), len(removed), len(old)-len(removed)))
    assert sum(r[2] for r in rows) == 19
    print('edges, prior triples, excluded, remaining', rows)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    balance()
    support()
    remaining()
