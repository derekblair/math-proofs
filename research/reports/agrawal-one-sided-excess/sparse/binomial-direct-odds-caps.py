#!/usr/bin/env python3
"""Exact rational budget for the written finite-binomial odds cutoff."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
from sys import argv

rates = [tuple(map(int,r.split())) for r in Path(argv[1]).read_text().splitlines() if r]
assert len(rates) == 17
thresholds = [54,50,42,33,28,24,20,16,14,13,11,11,12,12,12,13,24]
margins = []
for (r,d,cap),S in zip(rates,thresholds):
    a = Q(r,d)
    assert 0<a<1
    b = Q(isqrt(r*10**12//d),10**6)
    assert 0<b and b*b<=a
    C = 1/b-1
    G = (1-a)*min(1/(1+a+a*a/2),10/(27*a))
    z = Q(4,15)*a*S*S
    ez = sum(z**j/factorial(j) for j in range(21))
    stirling = Q(24*S*S, 24*S*S-1)
    bound = stirling*(Q(3,4)*C + 2*G/S) + 1/(a*ez)
    margins.append(Q(cap,2**56)-bound)
assert min(margins) > Q(5,100000)
print("17 exact positive margins, all greater than 5/100000")
print("thresholds q:", " ".join(str(S*S) for S in thresholds))
