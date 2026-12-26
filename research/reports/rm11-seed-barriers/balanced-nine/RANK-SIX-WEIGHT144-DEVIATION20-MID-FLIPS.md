# Deviation twenty: five flips and several lower branches excluded

This is an exact finite exclusion within rank six, weight 144 of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
The result is neither a Lean certificate nor a claim that balanced
nine-variable nonlinearity 242 is settled.

The scalar pairs and signed tests checked here are as follows. A rank
omitted from this table is not covered by the replay.

| Flips | Affine rank | Scalar pairs (low count, compulsory directions) |
|---:|---:|---|
| 5 | 4 | none |
| 5 | 5, 6 | (20,18) |
| 4 | 4 | (16,4), (20,4), (16,16), (20,16), (24,16) |
| 4 | 5 | (16,10), (20,10), (16,16), (20,16), (24,16), (24,22), (28,22) |
| 4 | 6 | (16,13), (16,16), (20,13), (20,16), (20,19), (24,16), (24,22) |
| 3 | 5 | (20,20) |
| 3 | 6 | (20,17), (20,20), (24,17), (24,20) |
| 2 | 5 | (16,12), (20,12), (20,18), (24,18), (24,24) |
| 1 | 5 | none |
| 0 | 5 | (20,20), (24,20) |
| 0 | 6 | (20,20) |

## Quotient circuit at four compulsory directions

For four flips and rank four at q=4, the four compulsory means
are -4 on an affine plane. Every exterior mean is -8 or +4,
which have identical local absolute-value menus. Quotient by the
plane direction and use the plane as origin. For each nonzero
linear form on the four-dimensional quotient, the complementary
hyperplane is pure exterior, so the projection of each row's
tags meets it in a positive even number, counting multiplicity.
Positivity implies that the projections span the quotient. Parity
implies that their sum is zero. Consequently there are at least
five tags in each row. This rules out surplus 12.

With surplus 16, some row has exactly five tags. The quotient
vectors of that row form a spanning five-circuit: they are
distinct and their sole dependence uses all five. Choose quotient
coordinates in which they are 1, 2, 4, 8, 15. The four plane-fiber
coordinates over the first four vectors can be set to zero by a
linear shear. By adding a common fiber translation and adjusting
the shear, the first four still vanish while the fifth can be
set to zero as well (the fifth vector is a sum of four). Thus
there is one tagged representative once the exterior is coarsened
to -8, and the exact signed row atlas gives no row.

## Other branches

For a pure exterior hyperplane, each row requires at least two
tags. If three such hyperplanes have empty common intersection,
each row requires at least three. More generally, some row has
at most floor((m-q)/3) exterior tags, since each local menu spends
at least as many surplus lows as its number of tags. Enumerate
these marked positions, respecting the necessary positive even
counts on pure planes and positive counts on any compulsory-free
plane containing a pure sector. Compress by exact affine maps and
then check for a signed row. Low-surplus cases can instead use the
complete signed triple join. For example the five-flip rank-six
case has three mean orbits, none giving a triple.

The four-flip rank-six (24,16) mixed case has eight row
classes and no aggregate compatible triple. The (20,13)
case has ten marked root orbits and no individual small row.
Together with the higher-flip replay, this excludes four or
more flips at deviation twenty.

## Factoring the scalar census

The original scalar DP uses four U and four V coefficients at a
direction. Its local menu is a Cartesian product: the U entries
contribute a cost and a capped singular-zero count; the V entries
contribute their low count. The two choices couple only at the
final target cost, 100-2(t+m), for each low count m. Compute the
V reachable counts once per mean table and the U reachable costs
independently by a bitset DP over the histogram of (quadratic
activity, deletion magnitude). Intersect the reachable target
pairs. This is exactly equivalent to the original scalar DP.

The two U ingredients are shifted together by the remaining
translation parameter, so their histogram is invariant: changing
the parameter reindexes all 64 directions. The V mean histogram
does not depend on this translation. One need not build all 64
joint histograms for each relative placement. This makes the
exact replay cheaper without changing the soundness boundary.

Replay with **python3 rank-six-144-t20-mid-flips.py** under C++20
(optional CXXFLAGS=-march=native). The full-rank shape and root
banks dominate runtime. Other low-flip rank-six branches are not
claimed here.
