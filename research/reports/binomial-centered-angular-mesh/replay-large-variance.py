#!/usr/bin/env python3
"""Directed rational replay for normal-regime binomial KL bounds."""
from fractions import Fraction as Q
from math import factorial, isqrt

den = 10**8
def sqrt_box(x):
    low = Q(isqrt((x.numerator * den**2) // x.denominator), den)
    return low, low + Q(1, den)

def upper_exp_neg(x):
    t = s = Q(1)
    for j in range(1, 33):
        t *= x / j
        s += t
    return 1 / s

def check(lo, hi, sig, margin):
    low = sqrt_box(lo)[0]
    high = sqrt_box(hi)[1]
    gaussian = (high + hi) / (10 * sig**2)
    # sqrt(a)*normalized discretization factor for the piecewise
    # Gaussian; in the two-sided case both half rates equal a.
    if margin == 1:
        gaussian = hi / (5 * sig**2)
    error = gaussian + Q(52, 45) / (sig * low) + Q(13, 15 * sig**2)
    tail = 2 * upper_exp_neg(lo * sig**2 / 24) / low
    return error + tail < margin * (1 - high)

def cover(low, high, sig, margin):
    stack = [(low, high, 0)]
    accepted = max_depth = 0
    while stack:
        lo, hi, depth = stack.pop()
        if check(lo, hi, sig, margin):
            accepted += 1
            max_depth = max(depth, max_depth)
        else:
            assert depth < 14, (lo, hi, sig)
            mid = (lo + hi) / 2
            stack.extend(((lo, mid, depth + 1), (mid, hi, depth + 1)))
    print(f"sigma >= {sig}: {accepted} closed intervals, max depth {max_depth}")

assert sum(Q(3,2)**j / factorial(j) for j in range(4)) > 4
cover(Q(1, 6), Q(7, 8), 20, Q(1))
cover(Q(1, 37), Q(7, 8), 65, Q(1, 2))
