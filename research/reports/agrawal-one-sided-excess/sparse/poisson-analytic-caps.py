#!/usr/bin/env python3
"""Exact rational scalar premises for the one-sided Poisson shortcut."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
from sys import argv

rates = [tuple(map(int, x.split())) for x in Path(argv[1]).read_text().splitlines()]
assert len(rates) == 17
scale = 2**56
D = 10**6
ue, le = [], []
for n, d, cap in rates:
    a = Q(n, d)
    assert Q(1, 169) <= a < 1
    b = Q(isqrt(n * D * D // d), D)
    assert b > 0 and b*b <= a
    H = 1/b - 1
    g = (1-a) * min(1/(1+a+a*a/2), 10/(27*a))
    U = H/2 + Q(2, 5)*g
    exponential_lower = sum((480*a)**k / factorial(k) for k in range(21))
    L = 3*H/4 + (1-a)/30 + 26/exponential_lower
    ue.append(Q(cap, scale) - U)
    le.append(Q(cap, scale) - L)
assert min(ue) > Q(56, 100000)
assert min(le) > Q(29, 100000)
print("17 upper and 17 lower exact positive margins: >56/100000 and >29/100000")

if len(argv) > 2:
    lines = Path(argv[2]).read_text().splitlines()
    cells = [tuple(map(int,x.split())) for x in lines if x and x[0].isdigit()]
    assert len(cells) == 1071 and all(len(z)==4 for z in cells)
    assert all(z[1] == w[0] for z, w in zip(cells, cells[1:]))
    upper = sum(z[0] < 1024 for z in cells)
    lower = sum(z[0] < 900 * 1024 for z in cells)
    assert (upper, lower) == (11, 265)
    print("Adaptive grid needs at most", upper, "upper and", lower, "lower cells, counting crossing cells.")
