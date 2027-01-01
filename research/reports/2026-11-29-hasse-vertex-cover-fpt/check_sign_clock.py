"""Check the sign and zero tests on the one-edge systems.

Compare a forward-difference extrapolation to fresh rational elimination
outside its initialization window. Check each candidate solution by the
original system of equations and the coefficient recurrence. All operations
use exact numbers. This script does not run the stack machine.
"""
from itertools import combinations
from math import comb, prod

from check_interpolation import dimensions, entries, reference
from check_successor_clock import (addresses, bumped, determinant_differences,
                                   negative_base, ordinary_matrix)
from check_writer_clock import right_sides


def extrapolate(row, shift):
    """Generalized binomial coefficients also allow negative shifts."""
    if shift < 0:
        return sum(c*(-1)**j*comb(j-shift-1, j) for j, c in enumerate(row))
    return sum(c*comb(shift, j) for j, c in enumerate(row))


def minor_factors(t):
    """The 77 factors are in increasing row order, with ones last."""
    x = [t*(i+1)+(i == 2) for i in range(6)]
    y = [t*(i+1)**2+(i == 4) for i in range(6)]
    yield from x
    yield from y
    for i, j in combinations(range(6), 2):
        yield x[j]-x[i]
        yield y[j]-y[i]
        yield x[i]*y[j]-x[j]*y[i]
    for i, j, k in combinations(range(6), 3):
        yield (x[i]-x[k])*(y[j]-y[k])-(x[j]-x[k])*(y[i]-y[k])


def check_factorization(row, first):
    """Compare two polynomials at 169 points, reusing the elimination data.

    The ordinary matrix has order 168 and affine entries. The proposed
    product has 42 linear and 35 quadratic factors. Its leading minus
    sign accounts for the machine ordering of equations and unknowns.
    """
    assert len(row) == 169
    for t in range(first, first+len(row)):
        assert -prod(minor_factors(t)) == extrapolate(row, t-first)

    # For each factor at 2, check the head and both differences.
    # Three augmented triples have negative heads but increase strictly.
    data = [list(minor_factors(t)) for t in range(2, 6)]
    assert all(len(xs) == 77 for xs in data)
    triples = list(combinations(range(6), 3))
    offset = len(data[0])-len(triples)
    changes = []
    for i, (a, b, c, d) in enumerate(zip(*data, strict=True)):
        assert b > a and c-2*b+a >= 0 and d-3*c+3*b-a == 0
        if a <= 0:
            assert i >= offset
            changes.append((triples[i-offset], a, b, c, d))
    assert changes == [
        ((2, 3, 4), -9, -7, -1, 9),
        ((2, 3, 5), -16, -6, 16, 50),
        ((2, 4, 5), -3, 13, 41, 81),
    ]
    assert all((-prod(xs) > 0) == (t in (2, 4)) for t, xs in enumerate(data, 2))
    print("Matched the negative product of 77 minor factors at 169 points. "
          "Three augmented triples change sign after point 2.")


def check():
    h, m, target, first = 2, (1,)*6, (1, 1), 5
    r = len(target)
    cols, rows = addresses(len(m), r)
    row = determinant_differences(h, m, r, first)
    assert len(row) == len(cols)+1 == 169
    assert negative_base(h, m, r, first)
    check_factorization(row, first)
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
