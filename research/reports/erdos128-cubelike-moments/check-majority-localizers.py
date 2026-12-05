"""Exact small checks for the order-eight majority-root localizers."""
from fractions import Fraction as F
from itertools import combinations, permutations

def edge(host, a, b):
    if a > b:
        a,b = b,a
    return int(a != b and bool(host >> (b*(b-1)//2+a) & 1))

def prefix_mask(host, perm):
    return sum(edge(host,a,b) << (j*(j-1)//2+i)
               for i,a in enumerate(perm) for j,b in enumerate(perm) if i<j)

def coefficient(host, rootmask, flagmask, S):
    total = 0
    for p in permutations(range(8)):
        if prefix_mask(host, p[:7]) != flagmask:
            continue
        if prefix_mask(host, p[:6]) != rootmask:
            raise AssertionError("prefix mismatch")
        belongs = 2*sum(edge(host,p[r],p[7]) for r in S) > len(S)
        total += 29-80*belongs
    return total

A=F(29,80)
C=F(253,10000)
assert F(3,2)*A*A-F(5,4)*A+F(9,32)==F(323,12800)<C
assert F(3,128)<C and 3*F(3,8)-F(5,4)<0

CASES = [[164150016, 15232, 244608, [4], 116], [108920832, 0, 1900544, [2], -4896], [127401984, 28672, 290816, [4], 232], [170988032, 6656, 1612288, [3], 116], [12861440, 4608, 70144, [1, 2, 3], 2784], [129957888, 30720, 1079296, [0, 1, 4], -12240], [115081216, 0, 950272, [0, 1, 3], -528], [165155328, 20992, 610816, [0, 1, 2], -102], [156766720, 28672, 421888, [0, 1, 2, 3, 4], 116], [98041856, 0, 1671168, [0, 2, 3, 4, 5], 1392], [98041856, 0, 327680, [0, 1, 2, 4, 5], -2448], [49561600, 16384, 1097728, [0, 1, 2, 3, 5], -612]]
for h,r,f,S,want in CASES:
    got = coefficient(h,r,f,S)
    assert got==want, (h,r,f,S,got,want)
print("Verified", len(CASES), "integer rows by", len(CASES)*40320, "labeled permutations.")
