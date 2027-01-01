"""Recheck the supporting lines below 129 and the partner prices at 131."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint100 import gain
from five_load import profiles


def census():
    print('edges slope intercept seven-floor strict-margin')
    for e in range(118, 129):
        g = 132-e
        slope = (34*g-1)//(g+4)
        b = 264-8*slope
        seven = (167-slope)//2
        assert seven <= 75
        for degree in range(9):
            floor = {7: seven, 8: 68}.get(degree, e-8*degree)
            assert slope*degree+b <= 2*floor+2*degree**2
        margin = 34*b-(34-slope)*2*e
        assert margin > 0 and margin <= 2*(g+4)
        print(e, slope, b, seven, margin)


def prices(t, v):
    # Entries by lengths 66,67,68,77,78,88. Work with twice the
    # gains and add eight to handle negative constants.
    if t == 3:
        rates, weights, factor = (12,12,8,8,2,0), (0,2,6), 2
    elif v == 0:
        rates, weights, factor = (10,12,12,12,12,12), (2,2,2), 4
    else:
        rates, weights, factor = (12,12,12,10,10,10), (1,3,3), 4
    r = dict(zip(combinations_with_replacement(range(6, 9), 2), rates, strict=True))
    w = dict(enumerate(weights, 6))
    for (i,j), rate in r.items():
        for z in range(i+j-9):
            n = 38+z-i-j
            assert 22 <= n <= 28
            floor = {22:42, 23:49, 24:58 if t == 2 else 56,
                     25:67 if t == 2 or i == 6 else 66,
                     26:{6:76,7:74,8:73}[i], 27:84, 28:93}[n]
            assert rate+(w[i]+w[j])*(z > 0) <= 2*floor+328-18*n+factor*z
    rows = [6]*(2+v)+[7]*(4-2*v)+[8]*v
    assert len(rows) == 6 and sum(rows) == 40
    total = sum(r[pair] for pair in combinations(rows, 2))+sum(w[d]*(d-4) for d in rows)
    for p in range(24 if t == 2 else 22, 25):
        overlaps = 3*t+p-22
        assert total-15*8-factor*overlaps >= 2*(29 if t == 2 else 43-p)
    return total


def compare(t, p):
    triples = 40+2*t+p-68
    sizes = (3,)*triples+(2,)*(34-t-p-triples)
    values = []
    for groups in combinations_with_replacement(range(5), 6):
        if sum(groups) != p:
            continue
        for labels in profiles(groups, sizes):
            rows = [{j for j, m in enumerate(labels) if m >> a & 1} for a in range(6)]
            for a, row in enumerate(rows):
                assert sum(bool(row & s) for s in rows)-1 >= len(row)+groups[a]-4
            assert sum(len(x & y) for x,y in combinations(rows, 2)) == 3*t+p-22
            values.append(gain(t, groups, labels))
    print('blanks private inventories minimum', t, p, len(values), min(values))
    return len(values), min(values)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    census()
    totals = [prices(t, v) for t, v in product((2,3), range(3))]
    print('unordered prices', *totals)
    assert totals == [210,210,210,180,180,184]
    for t, p, n, bound in [(2,24,188,29),(3,22,857,21),(3,23,736,20),(3,24,737,19)]:
        assert compare(t, p) == (n, bound)
