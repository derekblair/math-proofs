#!/usr/bin/env python3
"""Independent exact arithmetic controls for the denominator-100 paper bound."""
from fractions import Fraction

assert (Fraction(4, 25)*79 - (1 + Fraction(200, 21)))*2 + Fraction(4, 25) > 1
assert 5*(2 + Fraction(300, 21)) + Fraction(4, 3) + Fraction(1, 2) < 84
for ell in range(2, 6):
    h = (100*ell-1)//21
    c = 2*ell + 3*h - 2
    assert 396 >= 5*c + 4*(ell//3+1) + ell//2

direct = 0
for k_minus_one in range(200, 441):
    n = 2*k_minus_one+1
    gain = k_minus_one//100
    for ell in range(2*gain+2, n+1):
        cap = min(ell-2, n-4)
        best = min((ell-a)*cap + a*(a-1)//2 for a in range(ell+1))
        assert best >= ell*gain
        if n-ell >= 2:
            assert best == ell*(ell-1)//2-1
        else:
            assert best >= ell*(ell-1)//2-6
        direct += 1

small = 0
for k_minus_one in range(200, 12001):
    gain = k_minus_one//100
    for ell in range(2, 2*gain+2):
        q = 2*k_minus_one+1-ell
        d = 21*q//100
        h = ell*q//(d+1)
        c = 2*ell+3*h-2
        m0 = ell//3+1
        s = ell//2
        b = q-c
        threshold = 2*c+2*m0
        assert q-ell-2*h-1 >= 4*d
        assert q-h-1 >= gain
        assert b >= 2*threshold+s
        assert b-2*(threshold-1) >= s+2
        assert q-2*c >= 4*m0
        assert b-2*c-2*m0 >= 4
        for t in (0, s):
            remainder = ell+1-2*t
            m = (remainder+2)//3
            j = 3*m-remainder
            assert 1 <= m <= m0
            assert 0 <= j <= 2 and q-j+2*t+3*m == 2*k_minus_one+2
        assert (ell-ell//3)*((q+1)//2) >= gain*ell
        small += 1

print(f"{small} small-deficit rows; {direct} direct large-deficit minimizations")
