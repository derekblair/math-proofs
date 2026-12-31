"""Bound the positive bit total without using any submitted amounts.

Compile check_edge_orbits.c with -O3 -mpopcnt -fPIC -shared. Supply the
library path to check every distinct job. Neither checker invokes Lean.
"""
from argparse import ArgumentParser
from collections import Counter
import ctypes as c
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path

from check_edge_certificates import ordered, read
from check_interpolation import at

B, RUN = 1 << 15, 1848
BASE = B*RUN
WIDTH = 30


def low_parts(path, jobs):
    """The same window length works in every residue class of [0,BASE)."""
    lib = c.CDLL(str(path.resolve()))
    lib.prepare_orbits.argtypes = [c.c_uint]
    lib.prepare_orbits.restype = None
    lib.count_orbits.argtypes = [c.POINTER(c.c_uint32), c.c_uint, c.POINTER(c.c_uint64)]
    lib.count_orbits.restype = None
    raw = {}
    for first in (0, B//4):
        lib.prepare_orbits(first)
        for job in jobs:
            p, a, end = job
            assert 1 <= len(p) <= 7 and 0 <= a <= BASE <= end+1
            out = (c.c_uint64*3)()
            lib.count_orbits((c.c_uint32*len(p))(*p), len(p)-1, out)
            raw[job] = tuple(x+y for x, y in zip(raw.get(job, (0, 0, 0)), out, strict=True))
    for job, (seen, lo, hi) in raw.items():
        p, a, end = job
        assert seen == B
        for sign, points in ((-1, range(a)), (1, range(BASE, end+1))):
            for t in points:
                x = at(p, t)
                lo += sign*(x % B).bit_count()
                hi += sign*((x >> 15) % B).bit_count()
        assert 0 <= min(lo, hi) and max(lo, hi) <= 15*(end-a+1)
        yield job, (lo, hi)


def deficit(k, a, b):
    """1/2 minus the minimum mean of {x+i a/b}, 0 <= i < k, over x.

    A minimizer puts a point at zero. Moving sorted residue r[i] to
    zero subtracts k*r[i]/b and wraps i earlier points. Only the first
    index of a tie can maximize this improvement.
    """
    r = sorted(i*a % b for i in range(k))
    improvement = max(k*x-i*b for i, x in enumerate(r))
    return Fraction(1, 2)-Fraction(sum(r)-improvement, k*b)


@cache
def mean_bound(k):
    """Integrate an upper polygon on the Farey fractions of order k-1.

    For fixed pivot j the centered sum of {(i-j)v} is affine inside
    each gap, with one-sided limits at least the actual endpoint values.
    Taking the minimum over pivots gives a lower bound by the chord of
    the minima. Thus trapezoids overestimate the integral of the deficit.
    Neighbors a/b and c/d have gap 1/(bd).
    """
    assert k >= 2
    a, b, c, d = 0, 1, 1, k-1
    left, total = deficit(k, a, b), Fraction(0)
    while a < b:
        assert b*c-a*d == 1 and max(b, d) < k <= b+d
        right = deficit(k, c, d)
        total += (left+right)/(2*b*d)
        step = (k-1+b)//d
        a, b, c, d = c, d, step*c-a, step*d-b
        left = right
    assert (a, b) == (1, 1)
    return total


@cache
def constants():
    # Round mean deficits upward. All subsequent operations are integral.
    return [(k, -(-q.numerator*10**6//q.denominator))
            for k in (4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128)
            for q in (mean_bound(k),)]


def initial(p, a):
    """Forward differences through the degree for a convexity certificate."""
    row = [at(p, a+i) for i in range(len(p))]
    result = []
    while row:
        result.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]
    assert len(result) >= 3 and min(result[:3]) > 0 and all(x >= 0 for x in result)
    return result


def fractional_bounds(p, a, b, width=WIDTH):
    """Bound sum_t sum_{j>width} {p(t)/2^j} on [a,b).

    For m=2^j and x_i=p(a+i)/m, write d_i=Delta x_i, e_i=Delta d_i.
    Both are positive nondecreasing by the forward difference check.
    The same lower estimates work for {x_i} and {-x_i}, hence give
    upper estimates too. See VERIFY-187 for the window argument.
    """
    n = b-a
    assert n > 0 and width >= 0
    row = initial(p, a)
    first, d, e = row[:3]
    last = at(p, b-1)
    change = at(p, b)-first
    variation = at(p, b+1)-at(p, b)-d
    # Sum the Newton expansion. The infinite tail past 'top' contributes
    # exactly value/2^top, since 0 < p(t) < 2^top throughout.
    value = sum(x*comb(n, i+1) for i, x in enumerate(row))
    top = max(width, last.bit_length())
    lower = value >> top
    upper = -(-value >> top)
    # Group all further constant quotients in one geometric sum.
    stop = max(width, (first ^ last).bit_length())
    if stop < top:
        residue = value - n*((first >> stop) << stop)
        quot = (first >> stop).bit_count() * n
        # The same fractional identity applied at 'stop' includes the tail.
        lower = quot + (residue >> stop)
        upper = quot - (-residue >> stop)

    # For smaller moduli both variation penalties exceed n/2.
    first_bit = max(width+1, (min(change, variation)//n).bit_length())
    upper += n*min(stop-width, first_bit-width-1)
    rules = constants()
    for j in range(first_bit, stop+1):
        m = 1 << j
        # Integral comparison with a sawtooth of mean 1/2.
        floor = max(0, (n - (m//(4*d)) - (change >> j))//2 - 1)
        # K-point windows. Round down rewards and up each penalty.
        for k, mu in rules:
            if k > n or (k*k-1)*variation >= 6*n*m:
                break
            estimate = ((n-k+1)*(500000-mu)//1000000 -
                        (mu*m)//(1000000*e) - ((k*k-1)*variation)//(12*m) - 2)
            floor = max(floor, estimate)
        lower += floor
        upper += n-floor
    return lower, upper


def high_bounds(job, width=WIDTH):
    """Use geometric intervals to limit variation near the left endpoint."""
    p, a, end = job
    b = end+1
    assert 0 <= a < b
    low = high = 0
    while a < b:
        left = max(a, b*7//10) if b > 4096 else a
        lo, hi = fractional_bounds(p, left, b, width)
        low += lo
        high += hi
        b = left
    # sum_{j>w} {x/2^j} = popcount(x >> w) + {x/2^w}.
    n = end+1-a
    return max(0, low-n+1), high


def check(path):
    rows = ordered()
    weights = Counter(job for row in rows for job in row)
    counts = dict(low_parts(path, weights))
    print("Exact low 15 and next 15", *(sum(weights[j]*counts[j][i] for j in counts)
                                       for i in (0, 1)), flush=True)
    limits = {}
    digest = sha256()
    for job, copies in sorted(weights.items()):
        low = sum(counts[job])
        lo, hi = high_bounds(job)
        limits[job] = (low+lo, low+hi)
        digest.update((repr((job, copies, counts[job], limits[job]))+"\n").encode("ascii"))
    print("Positive bounds", *(sum(weights[j]*limits[j][i] for j in limits) for i in (0, 1)))
    print("Curvature rows SHA-256", digest.hexdigest(), flush=True)
    amounts = read(rows)
    assert amounts.keys() == limits.keys()
    for j, (lo, hi) in limits.items():
        assert lo <= sum(amounts[j]) <= hi, j
    print("Matched", len(weights), "distinct jobs,", weights.total(), "with multiplicity.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    check(parser.parse_args().library)
