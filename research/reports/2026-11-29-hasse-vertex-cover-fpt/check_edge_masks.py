"""Compare the larger sorted minors to each actual grid orientation.

Compute an initial window by rational elimination. Advance its differences
by addition, stopping at the first stable row as in HasseEdgeCurves. Compare
even the extrapolated values with independent cofactor expansions.
"""
from collections import Counter
from itertools import combinations

from check_grid_minors import oriented_minors
from check_interpolation import entries, reference


def initial_row(rows, cols, D, B):
    samples = []
    for t in range(2, 3+len(rows)):
        matrix = [[1 if p is None else D[q][p]+t*B[q][p] for p in cols] for q in rows]
        x = reference["det"](matrix)
        assert x.denominator == 1
        samples.append(x.numerator)
    row = []
    while samples:
        row.append(samples[0])
        samples = [b-a for a, b in zip(samples, samples[1:])]
    return row


def advance(row):
    return [a+b for a, b in zip(row, row[1:])] + [row[-1]]


def check():
    D, B = entries(2)
    curves = {}
    sizes = Counter()
    for g in range(16):
        for i in range(16):
            for k in range(4):
                mask = 4*(16*g+i)+k
                cols = tuple(p for p in range(10) if mask >> p & 1)
                if not 3 <= len(cols) <= 6:
                    continue
                sizes[len(cols)] += 1
                for ps in (cols, cols+(None,)):
                    for rs in combinations(range(6), len(ps)):
                        assert (rs, ps) not in curves
                        curves[rs, ps] = initial_row(rs, ps, D, B)
    assert sizes == {3: 120, 4: 210, 5: 252, 6: 210}
    assert len(curves) == 10_584
    first = {}
    for t in range(2, 29):
        visited = Counter()
        for rows, cols, x in oriented_minors(6, 10, lambda i, j: D[i][j]+t*B[i][j]):
            if len(cols)-(None in cols) < 3:
                continue
            key = tuple(sorted(rows)), cols
            swaps = sum(i > rows[-1] for i in rows[:-1])
            assert (-1)**swaps * curves[key][0] == x != 0
            visited[key] += 1
        assert visited.total() == 22_284
        for key, row in curves.items():
            rows, cols = key
            assert visited[key] == (len(rows) if None in cols else 1)
            if all(x*row[0] >= 0 for x in row):
                first.setdefault(key, t)
            else:
                assert key not in first
            curves[key] = advance(row)
    assert first.keys() == curves.keys()
    hits = Counter()
    for key, start in first.items():
        hits[start] += visited[key]
    assert hits[2] == 20_636 and max(hits) == 21 and hits[21] == 6
    print(f"{sum(sizes.values())} selections, {len(curves)} sorted determinants, "
          f"{visited.total()} oriented visits per point matched at 2..28.")
    print("First stable row by oriented visit", sorted(hits.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
