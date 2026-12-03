# Deviation twenty: six or more flips are excluded

This finite exact exclusion is for the rank-six weight-144
branch of Lou–Xu–Wang Open Problem 1 (balanced nine-variable
nonlinearity 242), not Lean verification. This note covers
only six through ten flips.

Here m denotes low Walsh entries and q compulsory
ternary-active directions. The low surplus is m-q, the U
defect budget is 100-2(20+m), with at least two singular
zeros, and the three non-origin V rows have occupied
weight 118-m/2-2w. The surviving scalar pairs (m,q) are:

| Flips w | Affine rank | Scalar pairs |
|---:|---:|---|
| 6 | 4 | (20,20), (24,20) |
| 6 | 5 | (16,14), (20,14), (20,20), (24,14), (24,20) |
| 6 | 6 | (20,20), (28,26) |
| 7 | 5 | (16,16) |
| 8 | 5 | (16,12), (20,12) |
| 10 | 5 | (28,28) |

The scalar algorithm uses the exact affine, alternating Gram,
signed root and active-sector census from the previous notes.
For t=20 its cap checks explicitly reject any correction of
absolute value greater than 18: neither sign can then give
a mean in [-14,10]. This keeps the real bound exact.

In the six-flip rank-five (24,14) and eight-flip rank-five
(20,12) cases, a row with at most three or two exterior tags
respectively must exist. Mark these tag sets, check the
necessary tag counts on pure exterior hyperplanes, then
compress by exact affine maps. The resulting signed row
replays give no row in the 13 and seven respective orbits.
The smaller budgets are excluded by a pure exterior plane
or the complete exact signed join. The rank-six (20,20)
case has five affine mean orbits and (28,26) one, all
excluded by the row and join checks.

Run **python3 rank-six-144-t20-high-flips.py** with C++20
(optional CXXFLAGS=-march=native).
