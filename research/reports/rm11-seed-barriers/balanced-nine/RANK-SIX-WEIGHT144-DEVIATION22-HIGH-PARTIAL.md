# Deviation twenty-two: partial exact exclusions

This addresses rank six, weight 144 within
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It does not close weight 144 or the original problem, and is
not Lean verification.

The previous all-flip proof handles w=11. The present census checks
every possible affine dimension for w=8 through 11, along with
selected ranks for lower flip counts. At w=9, the only scalar branch
is rank five with (m,q)=(18,16): its 20 means give one affine orbit
and no signed row. No scalar branch remains at w=8 or w=10.

Rank five is also excluded at w=4 through 7; at w=5 its scalar
bank is empty, and the other ranks/flip counts tested here either
fail the scalar condition or fail the exact signed joins. The
replay prints the whole scope, rather than implying that every
lower flip count is covered.

## Rank four at six flips

The single affine mean orbit has multiplicities
-14:15, -10:3, -6:1, -2:45. It has m=18 and q=4, leaving
14 surplus. The three non-origin ternary rows have total
occupied weight 98.

Some row has at most four tags. In fact the only magnitude
profile with at most **five** tags is the zero row. To certify
this, enumerate the exterior tags and each subset of the four
compulsory directions at which the row is nonzero modulo three.
For each selected support, an affine character normalizes its
signs on any affine basis. The sign choices remaining off that
basis are complete up to this normalization. The inverse Walsh
transform modulo three determines the unique ternary spatial
row; its integer forward transform then tests the actual local
menus, parity and budget. The replay checks that only the zero
magnitude profile is accepted.

The other two rows must both be nonzero, since one ternary row
can contribute at most 64 occupied entries, below 98. Each of
those two therefore needs at least six tags. The zero row
forces at least four surplus lows on the four compulsory
directions: every one of those directions has a minimum-cost
menu with all three magnitudes nonzero. Thus the three rows
spend at least 12+4=16, exceeding 14.

## Faster rank-six scalar pruning

Modulo three, a marked coefficient 2 is equivalent to -1.
On a fixed support, the modulo-three transform support size
therefore depends only on the xor of the form sign mask and the
marked-site mask. Multiplication by a restricted affine character
does not change that size. Cache this test on the quotient by
those affine characters, of dimension n-r-1 for a spanning input
of size n and affine rank r. This discards no additional scalar
solutions; all exact integer and U/V budget checks still run
for every surviving root.

Run **python3 rank-six-144-t22-high-partial.py** (C++20,
optional CXXFLAGS=-march=native). It uses the character-cached
scalar Gram census and the small-spectrum signed row checker.
