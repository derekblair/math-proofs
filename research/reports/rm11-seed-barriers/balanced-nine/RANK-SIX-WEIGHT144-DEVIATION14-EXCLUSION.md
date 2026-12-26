# Deviation fourteen is excluded for rank six, weight 144

This is a finite exact exclusion for the rank-six weight-144
branch of Lou–Xu–Wang Open Problem 1 on balanced nine-variable
nonlinearity 242. Other deviations in the branch remain open.
This is not Lean verification.

The scalar reduction uses the same affine augmentation,
restricted alternating Gram census, exact flip markings,
deletion signs and relative active-mask translates as the
deviation-twelve work. A root with w flips has 14-w support
positions, and the occupied weight of its three other V rows
must be 115-m/2-2w. The local U budget is 100-2(14+m),
with at least two singular zeros. The pairs below give
(m,q), where m is the low count and q is the number of
compulsory ternary-active directions:

| Flips | Affine rank | Surviving scalar pairs |
|---:|---:|---|
| 0 | 5 | (18,14), (22,14), (22,20), (26,26) |
| 0 | 6 | (22,20), (26,23), (26,26) |
| 1 | 5 | (18,16), (22,22) |
| 1 | 6 | (26,25) |
| 2 | 4 | (18,12), (22,12) |
| 2 | 5 | (18,12), (18,18), (22,18), (26,24) |
| 3 | 4 | (22,20), (26,20) |
| 3 | 5 | (22,20), (26,26) |
| 4 | 4 | (18,16), (22,16) |
| 4 | 5 | (22,22) |
| 5 | 4 | (26,24) |
| 7 | 4 | (30,28), (34,28) |
| 7 | 5 | (34,34) |

All other pairs are excluded by the scalar census. Each surviving
mean table is compressed only by exact color-preserving affine
isomorphism. Except for the special branches below, the pure
exterior hyperplane lower bound or the complete signed Walsh row
atlas with a triple join excludes the entire table. These joins
test weight, the full sorted local magnitude menus, and exact
total surplus.

## Two mixed exterior cases

In the zero-flip rank-five 22-low case and the two-flip rank-four
22-low case there is one pure exterior hyperplane H with mean -8,
as well as exterior mean -2 sectors. If a row has a tags on H
and e other exterior tags, a must be even and at least two.
Both other rows together contribute at least four lows to H.
Each of the e tagged sectors uses at least two exterior lows.
Writing b=m-q gives the necessary condition

    a + 2e + 4 <= b.

The row atlas can restrict to tags obeying this condition without
excluding any row in a feasible triple. The checker still uses
the exact mixed local menus when joining the rows. The rank-five
case has 14,608 distinct allowed rows in 400 pure-mask groups.
The rank-four case has 13,440 rows in 992 groups. In both cases
there is not even a triple with the required aggregate weight
and pure-hyperplane mask incidence.

## Seven flips and 34 lows

Here the U root vanishes and its defect budget is four, just as
in the previously checked
[deviation-ten sparse U argument](RANK-SIX-WEIGHT144-DEVIATION10-EXCLUSION.md).
At least two singular zeros are mandatory, and an active mean-zero
change costs at least four. Thus all four units are singular
zeros. The exact signed small-U atlas then gives a row whose
Walsh coefficients are all divisible by eight: its ternary row
is zero or its spectrum has eight magnitude-eights and no
other nonzero magnitudes.

Every V magnitude in the remaining mean banks is divisible by
four. The quadratic part of Walsh divided by four modulo two
is the binary second moment of support. Complementary U,V
occupations have identical second moments, so the corresponding
V parity is affine. The mean -14 sectors force it to vanish,
and their affine span is the entire six-space in every candidate.
Hence the V parity vanishes everywhere. Each mean -10 or +6
sector would need a nonsingleton local menu, with four in every
row at the singleton. The rank-four case would need 12 such
changes out of only 6 extra lows; the rank-five case needs 16
with none available. This excludes both.

## Replay

Run **python3 rank-six-144-t14-exclusion.py** with a C++20
compiler. It recompiles the scalar and signed-row tools and
recomputes every branch. Mixed exterior branches use
**rank-six-144-t14-mixed-pure-join.cpp**. The small U atlas
used above is the same finite check as at deviation ten.
