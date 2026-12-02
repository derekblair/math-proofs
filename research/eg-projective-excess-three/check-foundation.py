#!/usr/bin/env python3
"""Exact checks of small link facts and rational inequalities in PROOF.md."""
from fractions import Fraction as Q
from itertools import combinations, product


def adjacent(x, y, n):
    return (x-y) % n in (1, n-1)


def ee(selected, n):
    return sum(adjacent(x, y, n) for x, y in combinations(selected, 2))


masks = 0
for size in range(4, 7):
    for X in combinations(range(6), size):
        assert any(ee(T, 6) == 1 for T in combinations(X, 3))
        masks += 1
assert masks == 22

for P in combinations(range(6), 2):
    flank = [x for x in range(6) if all(adjacent(x, p, 6) for p in P)]
    assert len(flank) <= 1
assert max(len(P) for n in range(7) for P in combinations(range(6), n)
           if not ee(P, 6)) == 3

masks7 = 0
for size in (1, 2):
    for P in combinations(range(7), size):
        if ee(P, 7):
            continue
        assert any(len(set(T) & set(P)) == ee(T, 7) == 1
                   for T in combinations(range(7), 3))
        masks7 += 1
assert masks7 == 21

splits = 0
for r in product(range(1, 4), repeat=3):
    if sum(r) != 6:
        continue
    s = [4-x for x in r]
    assert sum(s) == 6 and all(x >= 1 for x in s)
    assert any(a + 6-b + 2 == 8 for a, b in zip(r, s))
    splits += 1
assert splits == 7

H0 = 9 + Q(6, 3)
H1 = 1 + 7 + Q(1+7, 3)
assert H0 == 11 and H1 == Q(32, 3)
assert (2*(6+H0-1), 2*(1+1+H1)) == (32, Q(76, 3))
assert (2*(6-1), 2*(1+1+7+Q(7, 3))) == (10, Q(68, 3))
assert -30 < -3*9
assert 7 + 7//3 < 11
assert 9 + 7//3 == 11 and 3*(11-2) < 33 <= 3*11
assert 3*(9 + 6//3) < 35
print(f"PASS {masks} six-seat masks, {masks7} seven-seat masks, "
      f"{splits} collar splits, and exact excess/closure arithmetic")
