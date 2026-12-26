# Weight 128 at deviation eight: root census and the rank-five exclusion

The [deviation-six exclusion](RANK-SIX-WEIGHT128-DEVIATION6-EXCLUSION.md)
leaves deviation eight as the first open case of the
rank-six weight-128 residue in the balanced nine-variable
nonlinearity 242 problem. This note narrows that case; it
does not close it and is not Lean-verified.

Write t=z+2w, with z root deletions and w root flips.
At t=8, the low count m is 16, 20, 24 or 28. The signed
root e has z+w=8-w nonzero terms. Every one is a unit
modulo three. Its ternary Walsh support Ω must have at
most m points because each nonzero active direction
needs at least one low across its radical fiber.

Translate the support of e to contain zero, select an
affine basis, and send its other basis points to the first
r unit vectors, where r is its affine rank. Its ternary
signs can be made all positive on this basis by a global
sign and a character. These coordinate and sign operations
preserve ternary transform weight. Enumerate the remaining
support points and their signs. An r-dimensional transform
weight replicates 2^(6-r) times in the full active space.
This replay checks 3,114 normalized choices.

The table gives every surviving ternary root type before
the real mean and complementary-support constraints:

| flips | deletions | affine rank | size of Ω | possible m |
|---:|---:|---:|---:|---:|
| 0 | 8 | 3 | 8 | 16,20,24,28 |
| 0 | 8 | 4 | 20 | 20,24,28 |
| 0 | 8 | 5 | 26 | 28 |
| 1 | 6 | 4 | 28 | 28 |
| 2 | 4 | 3 or 4 | 24 | 24,28 |

Five signed terms need at least 32 directions, which
excludes three flips entirely. Four flips at deviation
eight were excluded by the earlier real mean-cap
argument. Eight terms of affine rank six need at least
29 directions and are also excluded.

## Eight deletions, rank three: m is at least twenty

The only normalized low-support transform in rank three
is supported on a single quotient point, with magnitude
eight. Consequently Ω is an affine three-flat of the
active frequency space. The mean is 0 on it (the other
possibility -16 violates the cap) and -8 off it.

Each of the seven affine hyperplanes outside Ω that are
parallel to an extension of its direction subspace has
mean -8 throughout. In each non-origin V row its pair
projection g has entries in [-2,2] and transform magnitude
six except for lows of magnitude two. With no low its
centered transform vanishes modulo three and g is zero,
a contradiction. With exactly one low, g has 32 occupied
sites and squared norm 35, so only one site has magnitude
two. Modulating by its low character makes these entries
31 copies of 1 and one -2, up to a common sign. The low
would have magnitude 29, not 2. Thus at least two low
positions per row lie on each exterior hyperplane.

Every direction outside Ω belongs to four of the seven
hyperplanes. For each row the total exterior low count
is therefore at least ceiling(14/4)=4. At an exterior
mean--8 sector the number of lows is the number of
magnitude-two projected coefficients across the three
rows (local possibilities 0, 2 or 3). The eight required
interior lows and twelve exterior lows give m≥20.

If m=20, each row has exactly four exterior positions.
Their projections into the three-dimensional quotient of
the active frequency space by the direction of Ω form the
columns of a binary rank-three generator matrix of length
four and minimum distance at least two. Its image is the
even-weight code: any rank-three parity check omitting
a column would permit a weight-one word. Equivalently,
the four quotient positions are distinct nonzero points
of an affine plane not containing zero.

## Eight deletions, rank five: an exterior sector must change

Here m=28 and Ω has 26 directions. The root shift vanishes
off Ω in all ten normalized forms, so the exterior mean
is -8. Inside Ω the absolute root shifts are four on
twenty-four directions and eight on two. The cap forces
both eights positive; the shift sum 8t=64 then gives six
means -12, eighteen -4 and two 0. From the four-entry
radical table at these means, at most twenty magnitude-ten
projections can occur across the three V rows: each -4
or 0 sector contributes one only if it has exactly one
low. A multi-low interior sector can contribute magnitude
six to a given row, but at most two such sectors are
possible.

Call a V row clean if its 38 exterior magnitudes are all
six. Split this row into two five-dimensional spatial
slices. The quotient spectrum of each slice modulo three
is supported on M, the 13-point quotient of Ω; centered
inverse Walsh recovers the ternary slice. The replay
enumerates all 3^13 signed selections for each of the ten
normalized M. The two slice magnitudes A,B must be
complementary 0 and 6 at every exterior direction. At a
direction in M the absolute magnitudes of the corresponding
two full-row coefficients are A+B and |A-B|, both in
{2,6,10}. This condition does not require their signs.

Let f,g be the full-row counts of sixes and tens inside Ω.
Its weight is 23+f/2+3g/2 by Parseval and is even, since
the four-point radical inverses of Y are even. Hence
f+3g=2 mod 4. The replay checks all exterior-complementary
slice pairs, and for f≤2 the only relaxed pairs (f,g) are
(0,14), (1,15), (2,8), (2,12), (2,16), (2,24).
Thus each clean row uses at least eight tens. If there is
no change outside Ω, all three rows are clean and need
at least 24 tens, more than the available twenty.

Hence exactly one exterior sector uses the two surplus
lows, and the interior stays singleton. Its projection
affects precisely two rows. The third row is clean with
exactly fourteen tens and weight 44. These two other rows
each have one exterior magnitude-two coefficient.
For either such row the weight is 22.5+1.5g, so even
weight forces g=1 mod 4. Since only six tens are left
between them, their counts of tens are 1 and 5. In
particular one non-clean row has just one interior ten.
Its two slice magnitudes must be 4 and 6 at the unique
interior quotient position containing this ten and 0 and
2 at every other interior position. On the exterior they
are 2 and 4 at the unique anomalous quotient position and
0 and 6 at all others.

This single-row configuration is itself impossible.
The ten normalized masks M belong to one orbit under
coordinate permutations and frequency translations in
the five-dimensional quotient. For the chosen mask its
stabilizer under those operations covers all nineteen
exterior positions using five representatives. The
replay verifies both orbit claims explicitly.

For each representative exterior location x, enumerate
all 3^14 ternary spectra supported on M∪{x}, and rebuild
the five-dimensional slice by centered inverse Walsh.
Its integer spectrum must have magnitude 2 or 4 at x,
0 or 6 at all other exterior positions, exactly one
magnitude 4 or 6 in M, and 0 or 2 at every other position
in M. No individual slice meets these necessary conditions
in any of the five orbits. This closes the eight-deletion,
affine-rank-five branch at deviation eight.

Replay with Python 3 and C++20:
`python3 rank-six-t8-ternary-forms.py`;
`c++ -O3 -std=c++20 rank-six-t8-rank5-clean.cpp -o /tmp/rank5-clean && /tmp/rank5-clean`.


Final rank-five screen:
`c++ -O3 -std=c++20 rank-six-t8-rank5-one-ten.cpp -o /tmp/rank5-one-ten && /tmp/rank5-one-ten`.
