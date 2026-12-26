#!/usr/bin/env python3
from fractions import Fraction
from math import prod
from random import Random

r = Random(22861)
checks = families = double = 0
for _ in range(2500):
    forms = list(dict.fromkeys((r.randrange(1, 51), r.randrange(-30, 31))
                               for _ in range(r.randrange(3, 12, 2))))
    if len(forms) < 2:
        continue
    k = len(forms)
    remainders = {}
    for i, (a, b) in enumerate(forms):
        for s in (-1, 1):
            q = Fraction(s - b, a)
            v = prod(c * q + d for j, (c, d) in enumerate(forms) if j != i)
            rem = prod(c * (s-b) + a*d for j, (c, d) in enumerate(forms)
                       if j != i) - a**(k-1)
            assert rem == (v - 1) * a**(k-1)
            remainders[i, s] = rem
            for t in (100, 101, 113, 142):
                vals = [c*t+d for c,d in forms]
                p = vals[i]
                n = prod(vals)
                for e in (1, 3):
                    assert (a**(k-1)*(n - p**e) - s*rem) % (p-s) == 0
                    checks += 1
    assert any(remainders.values())
    neg = min(range(k), key=lambda i: Fraction(-1-forms[i][1], forms[i][0]))
    pos = max(range(k), key=lambda i: Fraction(1-forms[i][1], forms[i][0]))
    for idx, s in ((neg,-1),(pos,1)):
        roots = {Fraction(s-b,a) for a,b in forms}
        assert bool(remainders[idx,s]) == (len(roots)>1)
    double += any(remainders[i, -1] and remainders[i, 1] for i in range(k))
    families += 1
print(f'{checks} exact congruences; {families} nontrivial families; {double} double obstructions')
