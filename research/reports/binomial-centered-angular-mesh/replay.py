#!/usr/bin/env python3
"""Exact rational verification of the centered angular-mesh constants."""
from fractions import Fraction as Q

a_root = Q(913, 2500)
assert Q(2, 15) < a_root**2
lo, hi = Q(157, 50), Q(22, 7)
assert hi / 2 < Q(627, 500)**2
assert lo**2 / 48 > Q(41, 200)
assert hi**4 / 2560 < Q(39, 1000)
assert Q(2) / lo < Q(799, 1000)**2
assert (1 - Q(293, 1000))**2 < Q(1, 2)
assert Q(8, 7) < Q(107, 100)**2
assert 2 * Q(799, 1000) * Q(293, 1000) * Q(107, 100) < Q(251, 500)
assert hi < 9 * Q(591, 1000)**2

def quartic(t):
    return Q(627, 500) * t * (1 - Q(41, 200) * t**2 + Q(39, 1000) * t**4)

bounds = []
for j in range(200):
    left, right = Q(j, 200), Q(j + 1, 200)
    bounds.append(quartic(right) + a_root * (Q(3591, 1000) - left**2))
assert max(bounds) == Q(199571207, 100000000) < 2
assert Q(5429, 5000) + Q(1251, 500) * a_root < 2
assert Q(2591, 1000)**2 < 37 * Q(171, 400)**2
print(f"{len(bounds)} boxes verified; maximum = {max(bounds)}")
