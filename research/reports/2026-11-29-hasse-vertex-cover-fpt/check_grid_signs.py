"""Finite sign check for the two-label core, in each tested orientation.

An order-d determinant has degree at most d because each entry is affine
in t. Thus its (d+1)st forward difference vanishes identically. If the
head is nonzero and every difference through order d has the head's
sign or is zero, advancing by addition keeps that sign forever.

This Python calculation uses no polynomial grouping or sign pairing.
It checks the resulting widening costs against the grouped grid model.
"""
from collections import Counter

from check_grid_growth import growth
from check_grid_minors import minors_extra, oriented_minors
from check_grid_setup import dimensions
from check_interpolation import entries


FIRST = 21
VISITS = 26_025


def stable(values, order):
    """Check the signed difference row and the next zero difference."""
    assert len(values) >= order+2
    head = values[0]
    ok = head != 0
    for _ in range(order+1):
        ok &= head*values[0] >= 0
        values = [b-a for a, b in zip(values, values[1:])]
    assert not any(values)
    return ok


def check():
    D, B = entries(2)
    M, c, W, _ = dimensions(2, 3)
    assert M == len(D) == 6 and c == len(D[0])-1 == 10
    negatives = []
    failed = Counter()
    samples = {}
    # Keep point 20 as a negative control. Point 28 gives the seventh
    # difference at 21 for the largest matrices.
    for t in range(1, FIRST+M+2):
        visits = zeros = negative = 0
        for rows, cols, x in oriented_minors(M, c, lambda i, j: D[i][j]+t*B[i][j]):
            assert x.bit_length() <= W
            visits += 1
            zeros += x == 0
            negative += x < 0
            if x == 0:
                failed[tuple(sorted(rows)), cols] += 1
            if t >= FIRST-1:
                values = samples.setdefault((rows, cols), [])
                assert len(values) == t-(FIRST-1)
                values.append(x)
        assert visits == VISITS and zeros == (5 if t == 1 else 0), (t, visits, zeros)
        negatives.append(negative)

    # Two vanishing minors in sorted order account for five oriented visits.
    assert failed == {((2, 3), (0, None)): 2, ((3, 4, 5), (0, 1, None)): 3}
    assert len(samples) == VISITS
    earlier_failures = 0
    for (rows, cols), values in samples.items():
        assert len(values) == M+3 and 1 <= len(rows) == len(cols) <= M
        assert stable(values[1:], len(rows)), (rows, cols)
        earlier_failures += not stable(values, len(rows))
    assert earlier_failures == 6
    prefix = sum(negatives[:FIRST-1])
    tail = negatives[FIRST-1]
    assert prefix == 159_595 and tail == 7_926
    assert all(x == tail for x in negatives[FIRST-1:])
    print(f"Checked {VISITS} oriented minors at each of {len(negatives)} points. "
          "All five zeros occur at point 1.")
    print(f"At {FIRST-1}, {earlier_failures} rows fail. All pass at {FIRST}. "
          f"Prefix negatives {prefix}, then {tail} per point.")

    for n in (3, 4, 5):
        _, _, width, G = dimensions(2, n)
        _, _, wide, end = dimensions(2, n+1)
        assert G >= FIRST-1 and end == G+1
        total = prefix + (G-(FIRST-1))*tail
        assert total == 7_926*G + 1_075
        change = growth(2, n)
        assert change.extension == (wide-width)*total
        bits, zeros = minors_extra(M, c, wide, lambda i, j: D[i][j]+end*B[i][j])
        assert zeros == 0 and bits == change.new_point
        print(f"Matched n={n} to {n+1} widening {change.extension} and endpoint {bits}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
