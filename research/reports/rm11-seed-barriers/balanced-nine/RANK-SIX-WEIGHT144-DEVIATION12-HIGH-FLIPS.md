# Deviation twelve: three to six flips are excluded

This continues the rank-six weight-144 analysis for balanced
nine-variable nonlinearity 242 (Lou–Xu–Wang Open Problem 1).
It is a written and finite exact replay, not Lean verification.
The zero-, one-, and two-flip branches are not covered here.

The scalar census uses the affine support-shape, restricted polar
Gram, flip mark, and signed deletion enumeration of the earlier
reports, the U defect budget 100 - 2(t+m), and at least two
singular zeros. Here t=12, m is the number of low V coefficients,
and m is a multiple of four. For w flips, the V non-origin rows
have total occupied weight 114 - m/2 - 2w. The surviving scalar
possibilities with at least three flips are:

| w | Affine dimension | Compulsory directions | Lows m |
|---:|---:|---:|---|
| 3 | 4 | 24 | 24 |
| 4 | 3 | 8 | 16, 20, 24, 28 |
| 4 | 4 | 20 | 20, 24, 28 |
| 6 | 3 | 24 | 24, 28, 32, 36 |
| 6 | 4 | 36 | 36 |

The other dimensions and five flips fail the complete scalar
check. For three flips the one surviving mean orbit is tight;
the exact signed V join finds no triple with the required weight
and every local singleton or no-low menu.

A pure exterior hyperplane may contain mean -8, mean 4, or
both. Both means have exactly the same three local magnitude
menus and costs: (6,6,6), (2,2,6), (2,2,2) with 0, 2, 3
lows, respectively. Each row therefore needs a positive even
number of at least two tags on such a hyperplane. This rules
out budgets with less than six surplus when such a hyperplane
exists.

## Four flips

In dimension three the eight active positions are an affine
three-flat (verified by the seven disjoint pure hyperplanes).
Their means are -12 or -4, and the possible magnitudes there
are a subset of {2,6,10}. Every exterior sector is pure in the
sense above. Thus the
[seven-plane atlas](RANK-SIX-WEIGHT128-DEVIATION8-RANK3.md)
applies throughout m <= 28: some row has at most six exterior
tags and at least four, a pure exterior hyperplane meets
exactly four of those tags, and the complementary pair
table is impossible in the already checked zero-, one-
and two-extra-tag cases. This transfer does not require
the original interior means to be equal.

In dimension four at m=20 and 24 there is a pure exterior
hyperplane but too little surplus. At m=28 the surplus is eight,
so some row must have at most two exterior tags. Mark the zero-,
one- and two-tag sets, distinguishing mean -8 and mean 4, then
compress by exact affine maps. There are 20 marked mean orbits.
The complete signed row replay finds none.

## Six flips

In dimension three at m=24 and 28 there is again a pure plane
and too little surplus. At m=32 the marked atlas has nine orbits
with at most two exterior tags. It permits only the scalar row
profile with two tags, four interior sixes, six interior tens,
and occupied weight 34. A row with at most two tags must exist.
Its four interior sixes require at least two surplus units.
Every row needs two exterior tags, so together they consume
the other six units. Consequently all three rows have exactly
two exterior tags and require four interior sixes each, which
the two available interior units cannot supply.

At m=36 in either dimension, the U root is zero and its defect
budget is four. At least two singular zeros are mandatory.
Hence no active sector may change (an active mean-zero change
costs at least four), leaving four singular zeros in all.
As in the [deviation-ten sparse-U case](RANK-SIX-WEIGHT144-DEVIATION10-EXCLUSION.md),
there is a row with at most ten ternary terms and at most two
magnitude-four coefficients, of occupied weight zero or eight
by exact enumeration. But the per-direction maximum V
magnitudes give an occupied weight at most 48 for any row in
these mean banks, so every complementary U row has weight at
least 16. This is impossible.

## Replay

Run **python3 rank-six-144-t12-high-flips.py** in this directory
with a C++20 compiler. For the transferred seven-plane atlas
run **python3 rank-six-t8-rank3-inside.py**. The marked signed
rows use **rank-six-144-t12-marked-row.cpp**, which accepts
any ternary-inactive mean that admits an exterior tag.
