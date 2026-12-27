"""Check the first two inactive columns and one-edge level charges.

These are arithmetic comparisons. The determinant duration uses a formula,
and the two-column checks do not cover the full ten-column grid.
"""
from collections import Counter

from check_grid_det import det_ticks
from check_grid_minors import oriented_minors
from check_interpolation import dimensions, entries
from check_successor_clock import successor, table_times


def mask_values(t):
    """Subtract the last row before expanding the column of ones."""
    def entry(q, p):
        return t*(q+1)**(p+1) + (q == 2*(p+1))

    for word in range(255, -1, -1):
        cols = tuple(p for p in range(2) if word >> p & 1)
        rows = tuple(q for q in range(6) if word >> (q+2) & 1)
        if len(rows) != len(cols):
            continue
        for k in (None, *range(6)):
            if k in rows or (k is None and not cols):
                continue

            def at(i, j):
                x = entry(rows[i], cols[j])
                return x if k is None else x-entry(k, cols[j])

            value = 1
            if len(cols) == 1:
                value = at(0, 0)
            elif len(cols) == 2:
                value = at(0, 0)*at(1, 1) - at(0, 1)*at(1, 0)
            if k is None:
                yield rows, cols, value
            else:
                yield rows+(k,), cols+(None,), value


def check_minors():
    D, B = entries(2)
    curves = {}
    zeros = Counter()
    for t in range(1, 10):
        visits = list(mask_values(t))
        expected = oriented_minors(6, 2, lambda i, j: D[i][j]+t*B[i][j])
        assert len(visits) == 153 and Counter(visits) == Counter(expected)
        for rows, cols, x in visits:
            if not x:
                zeros[t, tuple(sorted(rows)), cols] += 1
            if t >= 5:
                curves.setdefault((rows, cols), []).append(x)
    assert zeros == {(1, (2, 3), (0, None)): 2, (1, (3, 4, 5), (0, 1, None)): 3}
    assert len(curves) == 153
    for (rows, _), values in curves.items():
        head = values[0]
        assert head and len(values) == 5
        for _ in range(len(rows)+1):
            assert head*values[0] >= 0
            values = [y-x for x, y in zip(values, values[1:])]
        assert not any(values)
    print("256 masks, 153 visits per point at 1..9, five zeros at 1, all sign rows pass at 5.")


def check_levels():
    m = (1,)*6
    widths = [3, 4, 5] + [dimensions(2, n)[2] for n in range(4, 7)]
    for W in widths:
        det = det_ticks(168, W-1)
        for i in range(3):
            writers = list(table_times(2, W, m, 2, i))
            assert len(writers) == 168
            if i:
                assert all(y-x == 126*(9*W+11) for x, y in zip(previous, writers, strict=True))
            previous = writers
            assert sum(writers) == (2808288*W**2 + 113202936*W + 201832840440
                                    + i*(190512*W+232848))
            total = successor(2, W, m, (1, 1), i, False) + 11*(W-1)+25
            assert total == (336*det + 2809296*W**2 + 122695955*W + 201832881377
                             + i*(192024*W+234696))
    print(f"Matched all 168 writer increments and unsigned levels 0..2 at {len(widths)} widths.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_minors()
    check_levels()
