"""Cross-check the residue reductions against individual oriented minors.

This checks the batch data in HasseEdgeVisitData and the known terms in
the four absolute clocks. It does not run either stack program.
"""
import json
from math import factorial
from os.path import commonprefix
from pathlib import Path

from check_grid_growth import fixed
from check_grid_minors import oriented_minors
from check_grid_setup import dimensions
from check_interpolation import entries


HERE = Path(__file__).resolve().parent
LAST = dimensions(2, 6)[3]
BASE, OFFSET = 2**328, 2**320


def cost(x):
    if x < 0:
        return 321 - (-x-1).bit_count()
    return x.bit_count() if x else 2


def visits(t):
    D, B = entries(2)
    return oriented_minors(6, 10, lambda q, p: D[q][p] + t*B[q][p])


def batches():
    assert LAST == 60_555_271
    assert factorial(6)*(1 + LAST*6**10)**6 < OFFSET < (BASE-LAST)//2
    # Column selection numbers ignore the appended column of ones.
    samples = [[0]*8 for _ in range(256)]
    codes = {}
    for rows, cols, x in visits(BASE):
        p = sum(1 << i for i in cols if i is not None)
        assert (rows, cols) not in codes
        codes[rows, cols] = p//4, x
        samples[p//4][0] += 1
    assert len(codes) == 26_025
    for t in [*range(1, 22), LAST-2, LAST-1, LAST]:
        seen = set()
        for rows, cols, x in visits(t):
            key = rows, cols
            assert key not in seen
            seen.add(key)
            b, code = codes[key]
            assert (code + OFFSET) % (BASE-t) - OFFSET == x
            row = samples[b]
            if t == 1:
                row[1] += x == 0
                row[4] += cost(x)
            if t <= 21:
                row[2 + (t == 21)] += x < 0
            else:
                row[7+t-LAST] += cost(x)
        assert seen == codes.keys()
    return samples


def table(samples):
    return '[\n' + ',\n'.join('    ' + str(row) for row in samples) + ']'


def predictions(samples):
    for i, row in enumerate(samples):
        yield f"EdgeVisits batch {i} charges {row}."


def check():
    samples = batches()
    data = (HERE / 'HasseEdgeVisitData.lean').read_text()
    assert table(samples) in data
    totals = list(map(sum, zip(*samples)))
    assert totals[:4] == [26_025, 5, 159_595, 7_926]
    print('Matched 256 batches and 624,600 oriented determinants.', totals)
    saved = json.loads((HERE / 'clock-predictions.json').read_text())
    grids = (HERE / 'HasseEdgeGridTotals.lean').read_text()
    drains = (HERE / 'HasseEdgeInspections.lean').read_text()
    fixed_prices = (HERE / 'HasseEdgeFixed.lean').read_text()
    prefixes = (HERE / 'HasseEdgePrefixes.lean').read_text()
    cutoffs = (HERE / 'HasseEdgePredictions.lean').read_text()
    for row in saved['one_edge']:
        n = row['n']
        _, _, w, g = dimensions(2, n)
        extension = (w-320)*(7926*g + 1075)
        known = fixed(2, n) + extension + sum(totals[4:n+2])
        if n == 3:
            tail = int(row['grid']) - known
            assert tail == 189863554165731 - totals[4]
            lo, hi = (g-1)*26025, (g-1)*26025*321
        assert f"gridFixed 2 {n} = {fixed(2, n)}" in fixed_prices
        assert f"Layout.gridInspections 2 {n} = {known-fixed(2,n)} + edgeTail" in drains
        assert f"gridTicks 2 {n} = {known} + edgeTail" in grids
        assert f"def edgeAdjusted (p : ℕ) := p - {tail} + edgeTail" in cutoffs
        assert f"{lo} ≤ edgeTail ∧ edgeTail ≤ {hi}" in drains
        assert known + tail == int(row['grid'])
        assert lo <= tail <= hi
        digits = []
        for name in ('grid', 'paired', 'adaptive'):
            baseline = int(row[name]) - tail
            digits.append(len(commonprefix([str(baseline+x) for x in (lo, hi)])))
        assert digits[1] == digits[2]
        places = len(row['paired']) - digits[1]
        assert f"Leading {n-3} edgePaired{n} {places}" in prefixes
        assert int(row['paired'])//10**places == int(row['adaptive'])//10**places
        print(f'n={n} fixed {fixed(2,n)} extension {extension} known {known} '
              f'prefix lengths {digits}')
    return samples


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    check()
