# A signed 33-point spectrum needs minimum-direction span of dimension at least seven

In the 33-point, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
let U be the span of the directions attaining the minimum cut.
The [unsigned lower bound](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-MINIMUM-DIRECTIONS.md)
gives dim U ≥ 6. The [polar-rank exclusions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-POLAR-ZERO.md)
force the quadratic digit to be identically zero on U if dim U=6.
The unsigned case is real, as shown by the
[Lean-checked support](RankSixPolarZeroWitness.lean). But no support of
that dimension admits a signing with the required ten correction sites.
Consequently, dim U is at least seven in the signed branch. This is
a written reduction with exact external replays, not an end-to-end
Lean proof. It does not settle the original Boolean-function problem.

## Exact finite intake

Normalize by translating the XOR of the 33 sites to zero and choosing
six minimum directions as coordinate axes. Write the ambient space in
coordinates dual to U and to its two-dimensional complement. The digit
is Q(y,t) = b_t·y + c_t, with b_t linear in t. Enumerating the cross-image
subspaces of dimensions zero, one and two gives 715 subspaces up to
labeling, or 23 up to permutations of the six axes. Choose a basis of
each image and let c range over all eight functions on the three
nonzero t. All such c are quadratics with zero constant on a two-cube.

The 11,438 labeled rows become 366 canonical rows and 62 distinct
energy templates. For each template the cost of a projected cell of
size n is obtained by inspecting all subsets of its four inner
points. The independent checker verifies every integer dual bound
against the exact columns and target. The 30 certified failures
eliminate all cross ranks below two. The 32 remaining energy templates
all have full cross image. A change of basis on U puts the two cross
characters on two distinguished axes. The remaining quadratic c can
be removed by an ambient linear change y←y+L(t), fixing U pointwise.
Indeed b_t·L(t) can realize any quadratic with zero constant on the
two-cube: the two diagonal coefficients and the sum of the two
off-diagonal coefficients can be chosen independently. The change
fixes the origin and preserves all unsigned and signed cut constraints.
Write projected physical coordinates as (x,b) in F2^2 × F2^4, where
b=0 contains the four distinguished cells.

Let z indicate inclusion of the normalized origin, n0 be the
occupancy of its projected cell, a the number of minimum directions,
v the number of W=1 directions in U, and E the projected squared-mass
sum. The spectrum on nonzero U is in {-7,1,9}; elsewhere it is in
{-7,1} at digit zero or {-3,5} at digit one. The first two Walsh
moments give v=51+8 n0−2a and E=27+2a−6 n0. Globally the counts of
W=-7,-3,1,5 are respectively 96−a−8z, 2a−12−24z, 63+8z,
108+24z−2a. The third and fourth moment congruences and punctured
and extended MacWilliams nonnegativity are necessary conditions.

For each nonzero inner character t and projected point s, let X_s(t)
be the inner character sum of its chosen subset. With b_t=t on the
distinguished axes, squared-mass interpolation on the two allowed
Walsh levels gives
`sum_s X_s(t)^2 + 2 X_0(t) + 4 X_t(t) = 11`.
Also compare the actual exterior spectrum to the fixed row
`-1 - 6(-1)^(t dot y_x)`. The squared deviations, after the scaled
inverse, sum to 16(4a−8n0−16z) across the three rows: the only
nonzero deviations in Fourier coordinates are magnitude eight at
exterior W=1,-3. All fixed corrections in physical coordinates
are in the four b=0 cells. Their four masks can therefore be tested
against that exact budget, with ordinary-bin costs obtained from
their total occupancy and projected squared mass. The sum of the
16 inner-U coefficients at distinguished frequency zero also gives
N≤10 for the total occupancy N of b=0.

The exact special-cell test keeps 641 configurations, also when the
scalar intake does not assume parity or the tighter lower bound on a.
For ordinary bins, enumerate all 16-site subsets to obtain exact
local projected Walsh menus and energy tuples. The 16-entry Fourier
inversion in b bounds every allowed mass profile. Quotient its
histogram by GL(4,2) using the full labeled matrices. The remaining
581 profile specifications are tested by enumerating the three
nonconstant projected x-Walsh rows and inverting them jointly,
preserving integrality and the actual local menu. One specification
is live: z=0, n0=3, a=30, v=15, E=69, N=9, with the four masks
(14,10,12,6) in the b=0 bin. In the ordinary bins, three are empty
and twelve have two points. Their squared projected mass is 48;
attaining this forces the two points in each ordinary bin to share
its x coordinate. The join enumerates 12,288 labeled projections.

## Lifts and signings

The 12,288 projected patterns form a single orbit under linear
relabellings of b preserving the empty two-plane, and linear
shears x←x+L(b). The generators and all edges in this finite orbit
are checked. These maps fix the special masks and preserve both
label-XOR conditions below.

The three exterior row energies in the ordinary bins are 16 each.
Each of the twelve doubletons contributes a nonzero coefficient
±2 to exactly one of the three rows, so each row gets four
doubletons. On the four special cells the Fourier value is the
midpoint of the allowed two-level exterior palette. Thus the four
ordinary terms in each row must sum to ±4 for every projected
direction. This holds exactly when the product of their four signs
is always negative. At zero projected frequency this requires an
odd number of negative coefficients; its holding at all projected
frequencies requires the XOR of the four b labels and the XOR of the
four x labels to be zero. For each row a choice of coefficient sign
determines which pair of inner positions is used.

On the fixed projection there are six ordered partitions into the
three admissible four-cell groups, and 512 possible coefficient-sign
assignments for each. Inner shears v←v+L(b) fix the special cells and
identify these 3,072 supports into 24 representatives, each covering
128 of the lifts. The checker also verifies all representatives
directly against the exact unsigned Walsh histogram.

For each representative, fixing signs on nine affine-independent
sites by an affine character leaves 2^24 exhaustive sign classes.
A correction position is a zero of the signed Walsh spectrum modulo
three. Two exact implementations use different normalization bases,
one using byte residues and one using portable bitplanes. They agree
on all 24 full histograms. Across 402,653,184 normalized cases there
are **zero signings with ten zeros**. The minimum is 43 for every
representative. The 24 cases need not be distinct under larger affine
groups. The count is the number examined, not a count of global
inequivalent signings.

The [terminal](w136-m33-min12-rank6-signed-0939-terminal.log) lists
representative index, minimum, multiplicity at that minimum, sign
cases examined and cases with ten zeros. Concatenate the source
archive [part 0](w136-m33-min12-rank6-signed-0939-part-00.b64) and
[part 1](w136-m33-min12-rank6-signed-0939-part-01.b64) in order, decode
base64 and untar (gzip SHA-256
`06fcf8407576ea7d07ac50df06a3b9c9165bb83ec6f736ced7efd827048db4be`). Run
`OPENBLAS_NUM_THREADS=1 bash replay.sh` with Python 3, NumPy,
and a C++20 compiler.
