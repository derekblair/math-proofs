# Weight 128 at deviation six requires two flips and at least twenty-six lows

In the rank-six weight-128 profile, the previous
[deviation-four exclusion](RANK-SIX-WEIGHT128-DEVIATION4-EXCLUSION.md)
leaves t>=6. At t=6, six deletions are impossible, and the
only remaining root is two deletions and two flips, with
m=26 or 30. This is a written and exact-computational
restriction, not Lean verification.

The [small-root census](RANK-SIX-ZERO-ROOT.md) and t+m<=36
exclude one flip with four deletions and three flips
with no deletions. A six-deletion root must have ternary
transform support 24, and m=26 or 30. For a two-deletion
two-flip root, that support is 16, all in one affine
four-flat, and m=22, 26 or 30: each non-origin V row
needs at least two outside ternary positions, since
there are at least 25 unchanged mean--8 directions
outside the flat with nonzero magnitude six.

## Six deletions of affine rank four

The normalized six-term signed spectrum of affine rank
four with transformed ternary support 24 has real Walsh
magnitudes four on 24 directions and zero elsewhere.
The 24 directions are a product of a six-set in four
variables with the remaining two frequency bits.
Here the six-set is affinely equivalent to
{0,e1,e2,e3,e4,e1+e2+e3+e4}.

The Y means are -12 on six directions, -4 on eighteen,
and -8 elsewhere, as sum eta=8t=48. The corresponding moment calculation excludes m=30;
its exact certificates are checked in the replay.
For m=26, only two lows are available outside the 24
directions. A non-origin row with no outside ternary
support is called clean. If the extra lows are spent
inside, all three rows are clean. Otherwise one mean--8
sector has two lows and two rows are affected, so at
least one is clean.

In a clean row, each of the four spatial slices in the
last two coordinates has ternary Fourier support inside
the six-set. Generate all 729 signed ternary assignments
on that six-set and their exact centered inverses. At
each of the ten exterior four-dimensional frequencies,
the magnitudes in the four slices must be either
(0,0,0,6) up to permutation or (3,3,3,3): these are the
four-point inverses of the four signed magnitudes six.
Thus all slices have the same mask of magnitude-three
positions, and their magnitude-six masks partition the
complement. The exact mask check leaves only the mask
with all ten magnitude-three positions. The 224
admissible individual slices have weight 11 or 15.
Every clean row therefore has weight 44,48,52,56,60.

At m=26 the three non-origin v weights sum to 98, so they
cannot all be clean. In the remaining case all sectors
inside the 24 directions have one low. Their projected
magnitudes are (2,2,2) at mean -12 and (2,2,10) at mean
-4. In a clean row its weight is 24+3p/2, where p counts
the projected tens, so its only possible weight in the
above list is 48, with p=16 (there are only 18 tens in
total). Each of the other rows has one changed exterior
coefficient, hence weight (47+3p)/2. Evenness forces
p=3 mod 4 in both, consuming at least six of the two
remaining tens. Contradiction.

## Six deletions of affine rank three

The real root shift has magnitude two on three of the
eight quotient directions, magnitude six on the fourth
point of their affine plane, and zero on the other four.
This follows by evaluating the eight low-support phase
patterns or by the root census. The affected 24 directions
span an affine hyperplane, and every direction outside
it has unchanged mean -8.

For any spatial row project its integer Walsh spectrum
to this outside hyperplane. It is the Walsh transform
of a five-dimensional pair sum/difference g, with
entries in [-2,2]. If the projection has no ternary
term, invertibility modulo three makes g zero, contrary
to untouched magnitude-six entries. If the projection
has exactly one ternary term, all 32 entries of g are
nonzero modulo three. Parseval gives support 32 and
squared norm (31*36+4)/32=35, so exactly one |g| is two.
After removing the ternary character, g has 31 coefficients
1 and one -2, or their negatives, so its Walsh magnitude
at that one low position is 29, not 2. Therefore each
of the three rows needs at least two outside terms.
Only m=30 permits all six, consuming all extra lows.

The outside hyperplane projection now has two
magnitude-two entries and thirty magnitude-six entries
in each row. Its pair table g is nonzero on an affine
half of the five-variable spatial domain: the two ternary
characters agree there and cancel on the other half.
Its support is sixteen and squared norm 34, so six
entries have magnitude two. Remove the common sign
character on the occupied half. Its four-variable
projection then equals a constant plus three times the
indicator of a six-set, whose Walsh magnitudes at all
nonzero directions must be two. This six-set has XOR
zero. It must span affinely (six points in an affine
three-flat have nonzero XOR), so it is equivalent to
the canonical six-set above.

Consider the complementary five-variable pair projection.
On that first half its entries are sign values on the
complementary ten-set, zero at the six-set. On the other
half it is an arbitrary table with entries in {0,±2}.
If the spatial v row has weight w, that second table
has support (w-22)/2. This follows because on the
occupied half each of the ten unit differences costs one
entry and each of the six magnitude-two differences
costs two, whereas on the other half any nonzero
pair contributes two entries.

The inside hyperplane has 24 directions with magnitudes
four or eight (exactly one low in each), and eight with
magnitudes zero or twelve. If b and c count its eights
and twelves, Parseval gives w=23+3(b+3c)/4. For even
row weights, b+3c=4 mod 8. The three weights sum to 96,
so their only possible unordered allocations are
(26,26,44), (26,32,38), and (32,32,32).
For each allowed weight the solver-free C++ replay
enumerates all signed first-half and second-half tables
and measures the joint inside histogram. It finds c=0
at weight 26, c=1 at weight 32, c=2 or 4 at weight 38,
and c=5 at weight 44. None of the weight allocations
can produce six or eight twelves in total, whereas
the root census gives exactly six or eight unchanged
mean--2 sectors with one twelve each. This excludes
the six-deletion, affine-rank-three root.

## Two deletions and two flips: eliminate m=22

Here the altered ternary root support is one affine
four-flat of size 16. Every non-origin row needs at
least two outside terms; at m=22 the six excess lows
force exactly two per row. Their quotient directions
must be independent. As in the [deviation-four
calculation](RANK-SIX-WEIGHT128-DEVIATION4-EXCLUSION.md),
each outside coefficient has magnitude |16-3 N0| and
the row has weight 48-N0. The outside means here are
-14, -8, or -2. A ternary-active projection therefore
has magnitude 2, 4 or 8, giving weight at least 40.
Three such rows exceed the available 96 positions.
The m=26 and m=30 cases are not excluded.

Replays: `rank-six-128-t6-clean.py` (NumPy),
`rank-six-128-t6-rank3.py` (NumPy and C++20), and
`rank-six-128-t6-rank3-pair.cpp` (C++20).
