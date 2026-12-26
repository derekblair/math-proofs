# Every exceptional active sector has an even low count at distance 146

This is a necessary condition on the two remaining anisotropic rank-four,
weight-160 cases of Lou–Xu–Wang Open Problem 1. It is not a Lean proof
or a solution of either case. The same condition holds for both profiles:
(t,m,w)=(0,20,0) and (2,16,1).

Both profiles have 110 entries in the support of the half-sum u,
an empty distinguished fiber, and even support in every other fiber
(see the [twenty-defect](RANK-FOUR-M20-ODD-EXCLUSION.md) and
[one-flip](RANK-FOUR-ONE-FLIP-ODD-EXCLUSION.md) exclusions).
Write k_a for the number of magnitude-four coefficients in active
Walsh sector a. Away from those coefficients, the active sector
has magnitude twelve. No k_a can equal one: the ternary
inverse of a single nonzero coefficient cannot vanish in the
distinguished fiber. The singular zero relation h0+2 sum_a k_a=16,
with at least four distinguished-sector zeros, gives sum_a k_a<=6.
An odd count therefore forces one of the lists (3), (5), (2,3), (3,3).

For k in {2,3,5}, enumerate supports after affine normalization in
the four-dimensional radical frequency space. Translate one support
point to zero, send an independent basis of the remaining points
to the first r coordinate vectors, and enumerate all ordered-set
completions by combinations of the remaining points of that span.
Every support is represented. Fix the coefficient at zero positive
by a simultaneous sign change, and try all other signs. Retain
zero sum (the distinguished inverse coordinate is zero), integer
even inverse values and absolute inverse values at most 16.
This leaves 3, 2 and 5 possible magnitude multisets, respectively.

Reduce the active placements under the 120 linear isometries of the
normalized quadratic form. Each non-origin spatial row is ternary;
its local Walsh spectrum modulo three is supported only on the six
singular directions and the exceptional active directions. Enumerate
these ternary spectra and invert them exactly. Retain every even row
consistent with the magnitude multisets. Each row contributes support,
squared projection energies and occurrence counts of exceptional
magnitudes. In a singular direction, the zero set has even cardinality
and XOR zero: the integral even inverse makes all signed half-space
sums even. Thus the possible zero counts here are 0, 4, 6, 8 and 10; the
zero-active direction requires at least four as in the previous
[distance-144 calculation](RANK-FOUR-DISTANCE144-EXCLUSION.md).
The required summed projection energies are 64-4z_a for a singular
direction and 144-8k_a for an active direction, by Parseval.

The checker regenerates all 47 required integer totals: 22 for (3),
5 for (5), 12 for (2,3), and 8 for (3,3). Every total has a modular
separator: each admissible row has dot product zero modulo the
specified modulus, and the total does not. The replay verifies all
coefficients directly, using 24 moduli 144 and 23 moduli 720.
It does not call an optimizer.

The remaining nonflat active count lists are (2), (4), (6), (2,2),
(2,4), and (2,2,2); this argument does not exclude any of them. The
all-flat list was excluded separately. To advance, couple the exact
local half-sum row masks to the half-difference magnitudes on the
common singleton or zero-defect sectors.

Replay with Python 3 and NumPy:
`python3 rank-four-distance146-even-count.py`.
