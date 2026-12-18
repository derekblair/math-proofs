# Twelve local corrections are excluded in rank-six class 1

This is part of the 25-point, affine-rank-eight, weight-136,
distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It excludes one correction count, not the whole signed class.
This is exact external computation, not Lean verification.

The [radical quotient](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md)
gives 47 slots for this count. The earlier joint moment pass
excludes four. The other 43 split into 41 interior radicals
and two transverse radicals.

For an interior radical there are 32 tangent frequency pairs,
plus 32 omitted zero pairs. In the active and inactive halves,
use the two-site fibre net as the projected variable. The
suffix bitset tracks exactly the required number of selected
sites and the required number on centered zeros, and prunes
only when a tangent frequency's scalar menu becomes
unreachable. The exact join of surviving half-transforms gives
35,150 tangent rows. For each, the omitted pairs would have to
supply the remaining two squared masses and signed active mass.
None of these residual targets is reachable. A separate script
recomputes the palette signs and moment triple on every emitted
row and independently checks its residual obstruction.

For a transverse radical move it to coordinate 6 and normalize
the active half to bit 6 equal to zero. Each fibre in each
half is then a single point, and all 64 frequency pairs are
already included. The two counts of active sites are 2 and 4.
The former gives no local palette join. The latter gives
369,792 joins, but none satisfies the necessary signed mass.
Concretely, if U is the unnormalized Walsh transform of the
active correction row and s is the palette sign on the 64
representatives, the signed pins require the Walsh transform
of s to equal eight times the correction sign at each
occupied active site. By character orthogonality this requires
the scalar product of U and s to be eight times the active
count. No opposite-side search is needed.

Base64-decode the [replay archive](m25-r6-j1-twelve.b64), gzip
SHA-256 `f226e90317798fa3d5e557d08560af9f299b8e5945ad93e064316f739e029cc4`. Run `bash replay-k12.sh` after extraction.
The archive checks the local computations and their coverage
against the input representatives; the earlier report and its
archives cover the upstream quotient and moment reductions.
