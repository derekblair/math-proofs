# Deviation sixteen: all cases with at least four flips are excluded

This is another finite exact exclusion within the rank-six
weight-144 branch of Lou–Xu–Wang Open Problem 1 (balanced
nine-variable nonlinearity 242). It does not settle deviation
sixteen with fewer flips, and is not Lean verification.

The scalar census uses the previously checked affine shape and
restricted alternating Gram enumeration. For t=16 the root has
16-w sites, m+16 is a multiple of four, and the U defect budget
is 100-2(16+m). The other three V rows have occupied weight
116-m/2-2w. Here q counts compulsory ternary-active directions.

| Flips | Affine rank | Scalar pairs (m,q) |
|---:|---:|---|
| 4 | 4 | (16,12), (20,12), (24,12), (28,12), (24,24), (28,24) |
| 4 | 5 | (16,12), (20,12), (20,18), (24,18), (24,24), (28,24) |
| 5 | 4, 5 | (20,20) |
| 6 | 4 | (16,16), (20,16), (24,16) |
| 6 | 5 | (24,22) |
| 8 | 3 | (16,8), (20,8), (24,8), (28,8), (32,8) |
| 8 | 4 | (32,32) |

Seven flips and all unlisted dimensions fail the scalar check.
For w=5 or 6 the pure exterior plane bound or exact signed V
joins exclude every survivor. In particular the mixed
six-flip dimension-four case at m=24 has two affine mean
orbits. One supplies no signed row; the other has 2,304
magnitude rows but no compatible triple.

## Four flips

For every case with less than six surplus lows and a pure
exterior hyperplane, use the two-tags-per-row lower bound.
The tight 24-low cases have respectively five and eleven
mean orbits in dimensions four and five; the exact signed
joins give no triple.

In the remaining cases with budget b=m-q, some row must
have at most floor(b/3) exterior tags. The marked affine
atlas with all pure-plane count restrictions gives no such
row, except in dimension four at (m,q)=(28,12). In that
case the only possible small-row profile has five exterior
tags, three interior magnitude-sixes, two interior
magnitude-tens, and weight 32. Therefore all rows need
at least five exterior tags. Since b=16, at least two
rows have exactly five tags and require three interior
sixes each. There is at most one surplus low left on the
inside, which can yield at most two sixes. This is
impossible.

## Eight flips

In dimension three, q=8 on an affine three-flat, with
normalized means +8 on the flat and -8 outside. The
inside menu has magnitude two in all three rows.
The seven pure exterior hyperplanes force at least four
tags on each row. Some row has at most eight tags since
m-q <= 24. The
[earlier flat row atlas](RANK-SIX-WEIGHT144-DEVIATION8-FLAT32.md)
allows the wider inside magnitudes {2,6,10}; when repeated
through eight tags its small-row profiles nevertheless
always include a six or ten on the flat. Thus none fits
this case.

In dimension four the only surviving scalar pair is tight
at m=32. Since all deviations are flips, the U root is
zero. The small U defect-budget-four argument from
[deviation ten](RANK-SIX-WEIGHT144-DEVIATION10-EXCLUSION.md)
shows that some U row has occupied weight zero or eight.
But each V row has occupied weight at most 48 from the
mean-specific maximum Walsh magnitudes in this bank.
Complementarity requires every U weight to be at least
16, a contradiction.

## Replay

Run **python3 rank-six-144-t16-high-flips.py** with a C++20
compiler. It runs **rank-six-144-t16-all-flips.py** and then
the scalar, marked-row and exact-join checks for the other
high flip counts.
