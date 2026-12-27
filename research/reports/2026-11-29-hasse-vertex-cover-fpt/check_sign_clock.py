"""Check the sign and zero tests on the one-edge systems.

Compare a forward-difference extrapolation to fresh rational elimination
outside its initialization window. Check each candidate solution by the
original system of equations and the coefficient recurrence. All operations
use exact numbers. This script does not run the stack machine.
"""
from math import comb

from check_interpolation import dimensions, entries, reference
from check_successor_clock import (addresses, bumped, determinant_differences,
                                   negative_base, ordinary_matrix)
from check_writer_clock import right_sides


def extrapolate(row, shift):
    """Generalized binomial coefficients also allow negative shifts."""
    if shift < 0:
        return sum(c*(-1)**j*comb(j-shift-1, j) for j, c in enumerate(row))
    return sum(c*comb(shift, j) for j, c in enumerate(row))


def check():
    h, m, target, first = 2, (1,)*6, (1, 1), 5
    r = len(target)
    cols, rows = addresses(len(m), r)
    row = determinant_differences(h, m, r, first)
    assert len(row) == len(cols)+1 == 169
    assert negative_base(h, m, r, first)
    D, B = entries(h)
    points = (2, 3, 4, first, first+len(row), *(dimensions(h, n)[0] for n in range(3, 7)))
    assert len(set(points)) == len(points)
    totals = [0, 0]
    for t in points:
        A = ordinary_matrix(h, m, r, t)
        det = reference["det"](A)
        assert extrapolate(row, t-first) == det
        assert det and (det > 0) == (t in (2, 4))
        sample = [[D[k][j]+t*B[k][j] for j in range(r+1)] for k in range(len(m))]

        def value(a, k, level):
            pop = tuple(y-x for x, y in zip(a, target, strict=True)) + (level,)
            return 0 if min(pop) < 0 else reference["reference"](sample, pop, bumped(m, k))

        bank = {key: value(*key, 0) for key in cols}
        for i in range(3):
            rhs = right_sides(h, m, target, t, i, bank, rows)
            bank = {key: value(*key, i+1) for key in cols}
            for equation, z in zip(A, rhs, strict=True):
                assert (i+1)*sum(c*bank[key] for c, key in zip(equation, cols, strict=True) if c) == z
            for (a, k), y in bank.items():
                assert y >= 0 and y.denominator == 1
                assert (y != 0) == all(x <= n for x, n in zip(a, target, strict=True))
                totals[y != 0] += 1
    assert totals == [len(points)*3*x for x in (144, 24)]
    print(f"{len(row)} differences, degree {max(i for i,c in enumerate(row) if c)}, "
          f"{len(points)} signed systems, {totals[0]} zero and {totals[1]} positive quotients.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
