# Polar rank two in a six-dimensional minimum span rules out the normalized origin

This concerns the 33-point, minimum-cut-twelve case in the rank-eight, weight-136, half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The result assumes that the minimum directions span a six-dimensional space U and the quadratic restricted to U has polar rank two. Under those assumptions the XOR-normalized point set cannot contain its origin. It does not exclude origin-absent configurations, polar rank zero, or higher-dimensional spans. The exact replay is not a Lean proof.

## Reduce to a single origin-included type

Enumerate the 16 basis-permutation orbits of polar-rank-two restrictions on a basis of six minimum directions. The [occupancy and energy relaxation](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-FULL-POLAR-ORIGIN.md) gives 2,096 distinct templates, of which 1,382 are excluded by independently checked integer duals. Among the remaining cases with the origin included, every restriction has weight 16 on U, with the ambient weight 128. The cross map has rank one and the two-dimensional complementary digit is the nonzero linear character of the second coordinate.

## Saturated radical projection

Let R be the four-dimensional radical of the restriction to U, and H the three-dimensional kernel in R of the nonzero cross character. In the quotient by the dual projection on H, the zero fiber contains the two special four-cell cosets A and B; all other cells have default inverse zero in the three exterior rows. In A the default inverse scaled by four is nonzero only on exterior row 2, with value 12 times the dual quadratic sign. In B rows 1 and 3 have default values −12 and 12 times this sign. The sign on each four-cell coset is positive at three positions and negative at one. At the origin cell the scaled defaults are (−4,8,−4).

For a cell of occupancy 0,…,4 the least total squared exterior energy is respectively (0,48,64,48,0) in an ordinary cell, (144,96,16,96,144) in a nonorigin A cell, and (288,144,160,144,288) in B. These are the energies from the exact four-local-point minimum. The origin cost additionally enforces inclusion of its inner zero.

The [projected moment identities](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-POLAR-AT-MOST-TWO.md), together with the projected weight enumerator, give an integer list of possible counts. Invert the H row to constrain the combined special mass, then distribute occupancies with their exact squared sum and use the local energies above. The surviving cases all have global origin-cell occupancy n0∈{2,3,4}, and the projected count of W=1 is exactly one. Their minimum exterior energy equals the entire available energy. Thus every actual local fiber must minimize, not merely stay near the minimum. The special mass is exactly twelve. From 33+Σ_{r∈H\{0}}W(r)=8·12 and W(r)≤9, every one of the seven nonzero H directions has W=9. Every other H-bin therefore has exactly three points.

In B each of its four cells has occupancy one. Its minimizing mask has the two targeted Walsh signs opposite. The three row contributions from B are consequently (−2,−4,2). In the other three A cells the occupancy multiset is (2,2,2) when n0=2, (1,2,2) when n0=3, and either (1,1,2) or (0,2,2) when n0=4. The origin and A masks can now be exhaustively listed with their prescribed minimum energies. Nothing is assumed about how ordinary fibers choose their masks.

## Exact three-point-bin join

For each special mask configuration compute the three required ordinary sums of squares using the exterior affine-square Parseval identities. Across H the exterior Walsh palettes are (−7,1), (−3,5), (−3,5) for rows 1,2,3. The sum at the special bin fixes exactly how many of the eight H-frequencies use each row's upper value. Enumerate those subsets and invert all three rows. At every other bin, the row at zero inner frequency is the known mass three. Inverting the four-point inner transform must give four nonnegative integer layer counts.

For each possible layer count, independently enumerate all three-point subsets of the 8×4 local sites. This gives the joint list of achievable projected squared energy and three exterior squared energies in that bin. A finite sum join across the seven bins must match the four target energies. The replay checks respectively **13,888**, **39,424**, and **20,160** compatible radical spectra at origin sizes 2, 3, and 4. None has the required energies.

The [terminal log](w136-m33-min12-rank6-polar2-origin-0907-terminal.log) and source archive contain the earlier checked duals and exact integer joins. Concatenate the numbered parts of `w136-m33-min12-rank6-polar2-origin-0907.tar.gz.b64.part*`, decode, verify SHA-256 `4231ee9009b4e0388a9f30a6681cc9499b6eeb40b605cf5aaa23351c5752340e`, unpack and run `bash replay.sh` with C++20, Python 3 and NumPy. The replay does not require an optimizer.
