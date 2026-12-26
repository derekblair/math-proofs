# Deviation eight: eight deletions of affine rank four are impossible

This closes the final eight-deletion branch in the
[deviation-eight root census](RANK-SIX-WEIGHT128-DEVIATION8-ROOTS.md).
The separate one- and two-flip cases remain open. Proof
status: written reduction and exact integer replay, not Lean.

The ternary support Ω is the preimage of five quotient
points, each with a four-point fiber. Directly checking the
ten normalized root masks shows that the five points are
contained in an affine three-flat of the four-dimensional
quotient, and that the real transform vanishes off Ω.
Therefore some affine active hyperplane H contains Ω,
and its complement C has mean -8. Inside H, Ω occupies
five cosets of a common two-dimensional subspace; the
other three cosets have mean -8. Inside Ω, the absolute
root shifts are four on sixteen directions and eight on
four. The cap forces the eights positive. The shift sum 64
then gives four means -12, twelve means -4 and four means
0. At most sixteen magnitude-tens occur across the three
non-origin V rows, by the four-entry lists at these means.

On C each row needs at least two and an even number of
magnitude-two positions, by the pair-table argument in the
[rank-three exclusion](RANK-SIX-WEIGHT128-DEVIATION8-RANK3.md).
There are at least twenty lows inside Ω and at least six
on C. Thus m must be 28. The counts on C are (2,2,2) or
(2,2,4), in some order.

## The clean H row bank

A row with two C lows has a five-dimensional outside
pair table g with magnitudes two at these lows and six
elsewhere. Modulo three the two low characters force
its support to be an affine half of sixteen sites.
Its squared norm is 34, so six sites have magnitude two.
With residue normalized to one on that half, g is one
minus three times the indicator of the six-site set D.
Every nonzero quotient Walsh magnitude of 1_D is two,
so D has XOR zero (all linear forms take the value one
an even number of times on it). It cannot lie in a
three-flat, because the remaining two points of the
three-flat would then have XOR zero. An affine basis and
the XOR condition normalize D to 0, the four basis vectors,
and their sum. This fixes the distribution of pair types
for the complementary table k: unit on the remaining ten
sites of the half, zero on D, and 0 or ±2 off the half.

Call H clean for a row if its twelve directions outside Ω
all have magnitude six. For r_C=2 and clean H, let f,g
count sixes and tens inside Ω. Its row weight is
25+(f+3g)/2 by Parseval, and evenness gives f+3g=2 mod 4.
The available extra lows imply f≤2. The exact row atlas
gives only (f,g)=(0,14),(1,11),(2,8).

To compute the atlas, enumerate the 155 possible spatial
three-spaces annihilating the common frequency two-space.
Its four cosets are the four slices of k. By modulation
one of the exterior spectral cosets can be labelled 0,
and the other two by distinct nonzero quotient frequencies
a,b. For each slice enumerate all signed pair values given
its ten-unit, six-zero, optional-double constraints, and
form its three-variable Walsh table. At a clean quotient
column the four projected magnitudes must be a permutation
of (6,0,0,0), or four threes with odd sign parity. Join those
choices on all three exterior columns. The other five
columns must transform to magnitudes 2,6,10. The atlas checks
139,749,120 unsigned joins and 122,952,960 signed joins.

If C has eight lows, its two r_C=2 rows have clean H and
all Ω entries are singleton, so each needs fourteen tens.
That exceeds the total sixteen. If C has six lows and no
exterior H change, all three rows are clean on H and need
at least eight tens each. This also exceeds sixteen.

## The one changed H sector

Only two surplus lows remain above the twenty in Ω and
the six in C. A changed exterior sector of mean -8 on H
must spend both; it affects exactly two rows. The third
is clean with fourteen tens. The two affected rows have
weight 24.5+1.5g each, since one outside magnitude six
becomes two. Their weights are even, forcing g=1 mod 4.
At most two tens remain between them, so each has just one.

With the anomalous exterior position in the quotient
column labelled 0, its four full-spectrum magnitudes are
(2,6,6,6) up to permutation. The replay explicitly inverts
all signs and positions, keeping the resulting signed
four-entry target, and uses the clean rules at a,b.
Inside Ω all full-spectrum magnitudes are two except for
one ten. Thus every slice has inner magnitudes at most
four, and at most one inner magnitude above two. Under
these necessary bounds there are no exterior joins, even
before checking the remaining full-spectrum columns.
This excludes the final branch.

Replay with Python 3 and C++20:
`python3 rank-six-t8-rank4.py`, with
`rank-six-t8-rank4-clean.cpp` and
`rank-six-t8-rank4-one-at-H.cpp` in the same directory.
