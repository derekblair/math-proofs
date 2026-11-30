#!/usr/bin/env python3
"""Directed exact checks for Poisson cubic cap and MGF interpolation."""
from fractions import Fraction as Q
from math import factorial

cap = Q(37, 100)
den = 512
last = Q(15, 2)
facts = [factorial(j) for j in range(41)]

def lower_exp(t):
    return sum(t**j / facts[j] for j in range(41))

def box(lo, hi):
    numerator = hi  # k=0
    for k in range(1, 8):
        if hi <= k:
            break
        power = 1 / lo if k == 1 else hi**(k - 2)
        numerator += power * (hi - k)**3 / facts[k]
    return numerator / lower_exp(lo)

assert Q(1) / lower_exp(Q(1)) < cap
assert 1 / last < cap**2
count = int(last * den) - den
worst = max(box(Q(i, den), Q(i + 1, den))
            for i in range(den, int(last * den)))
assert worst <= Q(369, 1000) < cap

c = Q(1, 2) + cap
z = Q(1, 4)
coef = 1 / (1 - z) + (1 - c) / z
r = Q(1, 8)
# Target minus upper bound divided by x stays positive, apart from x=0.
assert Q(3, 4) - coef + Q(5, 4) * r < 0
assert 1 - c + (Q(3, 4) - coef) * r + Q(5, 8) * r**2 > 0
print(f"{count} Poisson boxes, upper bound <= 369/1000; both tails and x <= 1/8 interpolation checked")
