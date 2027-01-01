"""Cross-check the residue reductions against individual oriented minors.

This checks the batch data in HasseEdgeVisitData and the known terms in
the four absolute clocks. It does not run either stack program.
"""
import json
from math import comb, factorial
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


def order_bound():
    """Charge a sign extension or a large minor for each extra 54 bits."""
    points = dimensions(2, 3)[3]
    # The ordinary minor is absent for d = 0. Each unused row contributes
    # one more determinant, with the appended column raising the order by one.
    counts = [comb(10, d)*comb(6, d)*((d > 0) + 6-d) for d in range(7)]
    cutoff = (factorial(5)*(1 + points*6**10)**5).bit_length()
    assert cutoff == 266
    wide = sum(counts[5:])
    negatives = 159_595 + (points-20)*7_926
    # Including negatives at the discarded point only increases this bound.
    limit = ((cutoff+1)*sum(counts)*(points-1)
             + (320-cutoff)*(wide*(points-1) + negatives))
    return counts, limit


def floors(n, m, a, b):
    """Sum floor((a*i+b)/m) for i below n by exchanging axes."""
    result = 0
    for _ in range(80):
        result += n*(n-1)//2*(a//m) + n*(b//m)
        a, b = a % m, b % m
        height = a*n + b
        if height < m:
            return result
        n, m, a, b = height//m, a, m, height % m
    raise AssertionError("unexpected fallback in affine inspection")


def bit_sum(n, a, b):
    assert a >= 0 and b >= 0 and a*n+b < 2**52
    return a*n*(n-1)//2 + b*n - sum(floors(n, 2**j, a, b) for j in range(1, 53))


def affine(x, cols):
    def recover(t):
        return (x+OFFSET) % (BASE-t) - OFFSET

    n = LAST-4
    a, b = abs(recover(3)-recover(2)), abs(recover(2))
    selected = (abs(x) < 2**355 and b > 0 and a*n+b < 2**52 and
                abs(x) == a*(BASE-2)+b)
    assert selected == (sum(p is not None for p in cols) <= 1)
    if not selected:
        return 0, 0
    def price(size):
        return bit_sum(size, a, b) if x > 0 else size*321 - bit_sum(size, a, b-1)
    for size in (0, 1, 23, 127):
        assert price(size) == sum(cost(recover(i+2)) for i in range(size))
    assert price(n)-price(n-37) == sum(cost(recover(i+2)) for i in range(n-37, n))
    return 1, price(n)


def batches():
    assert LAST == 60_555_271
    assert factorial(6)*(1 + LAST*6**10)**6 < OFFSET < (BASE-LAST)//2
    # Column selection numbers ignore the appended column of ones.
    samples = [[0]*10 for _ in range(256)]
    codes = {}
    for rows, cols, x in visits(BASE):
        p = sum(1 << i for i in cols if i is not None)
        assert (rows, cols) not in codes
        codes[rows, cols] = p//4, x
        samples[p//4][0] += 1
        selected, charge = affine(x, cols)
        samples[p//4][8] += selected
        samples[p//4][9] += charge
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
    assert totals[8:] == [366, 2961841881949]
    print('Matched 256 batches and 624,600 oriented determinants.', totals)
    saved = json.loads((HERE / 'clock-predictions.json').read_text())
    grids = (HERE / 'HasseEdgeGridTotals.lean').read_text()
    drains = (HERE / 'HasseEdgeInspections.lean').read_text()
    fixed_prices = (HERE / 'HasseEdgeFixed.lean').read_text()
    prefixes = (HERE / 'HasseEdgePrefixes.lean').read_text()
    counts, limit = order_bound()
    assert sum(counts) == totals[0] and sum(counts[5:]) == 3_234
    assert f'edgeTail ≤ {limit}' in prefixes
    cutoffs = (HERE / 'HasseEdgePredictions.lean').read_text()
    for row in saved['one_edge']:
        n = row['n']
        _, _, w, g = dimensions(2, n)
        extension = (w-320)*(7926*g + 1075)
        known = fixed(2, n) + extension + sum(totals[4:n+2])
        if n == 3:
            tail = int(row['grid']) - known
            assert tail == 189863554165731 - totals[4]
            assert f"edgeRemainder = {tail-totals[9]}" in prefixes
            assert f"edgeTail = {totals[9]} + edgeRemainder" in drains
            lo, hi = (g-1)*26025, (g-1)*26025*321
            assert lo <= tail <= limit < hi
            assert max(tail-lo, limit-tail) < 2**48
        assert f'EdgeResidues {n-3} edgePaired{n} (2^48)' in prefixes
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
