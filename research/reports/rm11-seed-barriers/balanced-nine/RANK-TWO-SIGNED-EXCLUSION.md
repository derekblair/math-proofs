# Anisotropic rank two excluded by signed completion

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897),
this excludes the anisotropic rank-two, weight-192 quadratic
residue profile. The proof uses the previous exact reductions
to two signed-defect templates, followed by three finite
checks below. It uses **separate** Walsh caps on the half sum
and half difference, not the withdrawn combined-cap
argument. The other residue profiles are not decided here.
This is computer-assisted, not verified in Lean or independently
reviewed.

## 1. Use the signs of the sparse active projections

Keep notation from the [support screen](RANK-TWO-SPARSE-SUPPORT-SCREEN.md).
For the three active characters a on the two-plane direction,
write J_a(z) for the integer four-point Walsh coefficient in
spatial fiber z. Its six-variable Walsh transform is the
active sector of Hu. Let k_a be the number of coefficients of
magnitude 4 in that sector, hence the ternary spectral support
size of J_a. We have sum k_a <= 12, the three counts have the
same parity, and no count is 1. Thus at least two counts
are at most four except possibly the profile (0,6,6).

For each known small count, list the actual ternary inverse
values, not just supports. A frequency translation moves one
of the spectral points to 0, and a global sign makes its
coefficient +1. Undoing these normalizations multiplies the
inverse by an affine sign character. At the empty fiber the
signed sum vanishes modulo three. After these normalizations,
the distinct (inverse support, inverse negative mask) counts
for k=0,2,3,4 are 1, 63, 1,953, and 119,133.

At each fiber the occupied positions of u are fixed. Enumerate
its at most sixteen sign patterns and their three ternary
projections. For every candidate tuple of low-spectrum masks,
enforce all prescribed zero/nonzero entries. The surviving
local relations on relative signs are either a singleton or
all relative-sign classes (the checker verifies this exhaustively).
A singleton prescribes pairwise sign products, which must
agree with ratios of affine sign characters over the entire
fiber space. Fixing the first relative phase as a reference
loses no solutions. For three known projections, also check
that the third pairwise phase is the product of the two
reference phases. Projections with k>4 remain unconstrained
in this step. The only surviving profiles are (0,6,6) and
(2,4,6).

For the census, one can use representatives of the zero-plane
orbits. The dependency-code isomorphism test fixes earlier
coordinates and tries every next image, giving a generating
set for the stabilizer via stabilizer-chain transversals.
The induced spatial actions are checked on all 256 entries of
each template, including the phase. They preserve the
occupancy condition under an affine change of fiber/plane
coordinates, and active characters can permute or acquire a
fiberwise affine phase, which is included in the screen.
The orbit sizes sum to 32,946 and 32,850, respectively.

## 2. Exclude the (2,4,6) profile by a half-fiber transform

In the k=2 sector, shift and sign its low frequencies to make
the two low values +4 at 0 and -4 at p. Its ternary inverse is
zero on p·z=0 and -1 on p·z=1. In the latter half, the integer
J_a is -1 on odd-size fibers, +2 on 2-entry fibers, and either
+2 or -4 on 4-entry fibers; empty fibers are impossible.
On this half the zero-frequency sum is (4-(-4))/2 = 4.
Consequently the number of -4 entries is forced. Enumerate
all placements among the 4-entry fibers and compute the
32-point Walsh transform there. Every other value must lie
in {0,±12}: it is, up to sign, half the difference of the
two corresponding full-sector values, both of magnitude 12.
The replay finds zero allowed placements in the 648 planes
with this profile, considering every nonzero p. The all-zero
residue half also cannot contain any singleton fibers.

## 3. Exclude the (0,6,6) profile by local energy

The k=0 sector has every Walsh coefficient of magnitude 12,
so its inverse J_a is divisible by three (the length 64 is
invertible modulo three). In a fiber its magnitude is at
most four, and its parity is the occupancy parity. Singleton
fibers are impossible and exactly sixteen 3-entry fibers
are required because the total squared energy is 144.
Each 3-entry fiber forces |J_a|=3 and the constant
projection C to have magnitude 1. In a 2-entry fiber,
J_a=0 forces |C|=2 exactly when the two positions have
opposite a-characters, and C=0 otherwise. In a 4-entry
fiber with J_a=0, the four-point Walsh spectrum is an affine
sign table's singleton, so C is 0 or ±4. Let p2 count the
specified 2-entry fibers and q4 the 4-entry fibers with
nonzero C. Since h0 = 32-2(0+6+6)=8, the energy of C is
64-h0=56. Therefore 16+4 p2+16 q4=56, or p2+4 q4=10.
In all 780 candidate planes, either the odd fiber count is
wrong or no active direction admits this equation.

## Replay and counts

Run `python3 radical-rank-two-signed-exclusion.py`. The earlier
documents and certificates are needed to reduce the original
rank-two case to these two templates. This checker needs
only Python 3.10+ and these adjacent sources.

| Template | Planes | Excluded by signed screen | Excluded at (2,4,6) | Excluded at (0,6,6) |
|---|---:|---:|---:|---:|
| 0 | 32,946 | 31,908 | 648 | 390 |
| 1 | 32,850 | 32,460 | 0 | 390 |
