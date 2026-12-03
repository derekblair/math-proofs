# Rank-six weight 128: deviation six is impossible

The [balanced nine-variable nonlinearity 242 question](https://arxiv.org/abs/2610.17897)
has an outstanding rank-six, weight-128 residue. This note
excludes its deviation-six branch by written reductions and
solver-free integer replay. It does not settle the entire
residue or give end-to-end Lean verification.

The [deviation-six reduction](RANK-SIX-WEIGHT128-DEVIATION6.md)
and [geometric screen](RANK-SIX-WEIGHT128-DEVIATION6-GEOMETRY.md)
leave only the two-deletion/two-flip root with thirty lows.
The [ten-C screen](RANK-SIX-WEIGHT128-DEVIATION6-C10.md)
requires at least one changed H sector and C-low counts
a permutation of (2,2,2) or (2,2,4).

## Projected row constraints

As in the preceding screens, the unchanged hyperplane C
supplies the five-variable pair table g, with magnitude-two
spectrum at r_C locations and magnitude six elsewhere. Its
complementary pair table k has unit magnitude on the unit
sites O of g, vanishes on the double sites D, and can be
zero or double on the zero sites Z. The three non-origin
spatial row weights sum to 92. For a row of weight w, with b
eights and u zeros on G, c twelves on H, and H ternary
energy d in units of sixteen, the energy identity is
4w = 88 - 2r_C + 3b + 9c + d - u.

The G means are -10 and -6. Each of their sixteen sectors
needs at least one low. A two-low G sector adds a zero to
two rows and does not change the total count of eights.
A three-low sector adds a zero to one row and removes one
eight. A four-low sector adds a zero to every row and
removes an eight. With n2, n3, n4 sectors of those types,
the surplus used on G is n2+2n3+3n4. All these statements are
checked directly on the four entries of each sector, using
the integer alphabet Y = -14,-6,2,10.

On H only the twelve mean--2 sectors can have lows. A clean
one contributes a single magnitude twelve. A changed sector
with 2, 3 or 4 lows instead contributes one of the
permutations of (0,4,8), (4,4,4) or (0,0,4), respectively.
After the G baseline, at most eight lows remain outside C,
so at most four H sectors can change.

## Lifting the residue masks

For a given row project k onto H by pairing along a nonzero
spatial direction p. The resulting sixteen-entry integral
table P has unnormalized four-variable Walsh coefficients
equal to the original H row (magnitudes 0, 4, 8, 12). The local
calculation uses ordinary integer sums; reduction modulo
three is used only to locate the nonzero residues of P.
Let l be the number of magnitude-four or -eight coefficients.
For l=0,1,2 the replay adapts the preceding pair atlases to
the enlarged G-zero budget. For l=3,4 the residue masks are
exactly the supports of sums of l distinct signed characters
over F_3. Frequency translation, a global sign, and spatial
translation give the normalized enumeration. An independent
loop over all supports and all signs checks equality of the
mask families, not just their counts (140 and 981).

On an active p-pair the possible magnitudes of P are 1 from
OD/OZ, 2 from OO/DZ, and 2 or 4 from ZZ; DD is forbidden.
DZ uses an occupied zero site, OZ can use one, and ZZ uses
one or two. On an inactive pair OD is forbidden, OZ gives
magnitude three with one occupied zero site, and the other
types yield zero. Inactive ZZ can use zero or two sites.
These are necessary rules from the magnitudes 0,1,2 of k.
The replay enumerates weights with these occupancy rules
and combines the norm of P with d+9c by Parseval. The
three- and four-term row atlas relaxes signed Fourier constraints,
so an empty aggregate still excludes the original case.

The norm-only combination has two relaxed survivors, both
with C allocation (2,2,4) and three two-low H sectors.
Each requires a row with r_C=2, l=3 and d=12. Thus the
three selected Walsh coefficients all have magnitude eight.
Translate their frequencies to {0,a,b} and normalize signs
so all three are +8. The fourth coefficient j on the plane
{0,a,b,a+b} must be 0 or ±12. For the four spatial cells
labelled by (a·x,b·x), the signed P sums must therefore be
(24+j,8-j,8-j,-8+j)/4. The inverse modulo three also fixes
P residues (0,2,2,1) on those cells.

For every normalized C mask and secondary pairing direction
the replay enumerates every pair of compatible signed k
values within each of the four cells. It requires the exact
cell sum and residue at each pair, then combines the
integer norms and occupied zero-site counts. Normalizing
the signs of the two nonconstant Walsh coefficients only
translates these cell labels; all four translations are
checked. This replaces the relaxed row atlas for
(r_C,l,d)=(2,3,12) and preserves the other cases as
relaxations. All 2,845 aggregate profiles now fail.

Replay with Python 3 and C++20:
`python3 rank-six-t6-m30-c68-screen.py`.
The two older C10 source atlases and the accompanying
`rank-six-t6-m30-high-h.inc` must be in the same directory.

Together with the earlier t=0,2,4 exclusions, this leaves
only even deviations 8 through 20 in the weight-128
rank-six residue. The separate rank-six weight-144 and
rank-eight residues are not affected.

## A deletion is necessary at deviation eight

At t=8 the bound t+m≤39 and divisibility of t+m by four
give m≤28. The four-flip root is twice a sum of four
distinct signed characters. Translate their support to
contain zero. If the other three characters are independent,
the sum is nonzero modulo three on forty active frequencies.
If their support is an affine plane with odd sign parity,
the sum is nonzero modulo three everywhere. Both exceed m,
since every active frequency nonzero in this ternary
transform requires at least one low.

In the even signed plane case, the nonzero transform is a
signed character of magnitude eight on an affine four-flat.
The active quadratic cannot be affine on a four-flat: its
polar form is nondegenerate on the six-dimensional active
space and a totally isotropic subspace has dimension at
most three. Consequently the transform, times the active
quadratic sign, is negative somewhere on its support.
The corresponding sector mean is -16, outside the
allowed interval [-14,10]. Thus four flips are impossible
at t=8. The independent replay is
`python3 rank-six-t8-four-flips.py`.
