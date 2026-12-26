# Deviation eight: two flips of affine rank three are impossible

This closes the affine-rank-three two-flip branch at 28
lows. The [corrected slice replay](RANK-SIX-WEIGHT128-DEVIATION8-EXCLUSION.md)
already excludes 24 lows. The distinct rank-four branch at
28 remains open. This is not Lean verification.

The [exact quadratic root bank](rank-six-t8-tight-root.cpp)
gives 135 normalized rank-three roots, each with 24 active
directions. Search the fourteen affine planes in the
three-dimensional frequency quotient. Their preimages are
affine hyperplanes of the active six-space. Each root has
an exterior hyperplane C disjoint from the active support.
For 63 roots all 32 means on C are -8. For the other 72,
there are sixteen means -8, twelve means -2, and four
means -14. The accompanying replay checks these exact
counts and identifies the hyperplane in every case.

There are only four surplus lows. In an exterior sector
the number of projected magnitudes not divisible by three
is at most its number of lows. Hence across all three
non-origin V rows there are at most four ternary terms
on C. In a row the coefficients on C are the integer
Walsh spectrum of a five-variable pair table g in [-2,2].
With no ternary term this pair table would be zero by
invertibility modulo three. This is impossible: even
four surplus lows leave unchanged mean--8 directions,
which require magnitude six in each row.

In the all--8 case every row needs at least two terms.
Indeed with one term the pair table has squared norm
35, so its 32 occupied sites have one double value.
Removing the sole residue character makes it 31 ones
and one -2, up to sign; the term has magnitude 29,
not the required two. Three rows would then need at
least six terms in total.

For the mixed case at least two of the three rows have
exactly one ternary term on C. In such a row remove its
sole residue character. The pair table is then
±(1−3 1_D), since all its entries are in [-2,2].
If d=|D|, the exceptional coefficient has magnitude
|32−3d| and the squared norm is 32+3d. The one term
has magnitude 2 at a mean--8 position, or 4 or 8 at a
mean--2 position. The other mean--8 projections are six,
the mean--14 projections are zero, and nonexceptional
mean--2 projections are zero or twelve.

Parseval forces the number c of magnitude-twelve
positions on C to be respectively 10, 11, or 8 for
exceptional magnitude 2, 4, or 8. For instance,
magnitude eight forces d=8, and then
32(32+3·8) = 16·36+64+144c, giving c=8.
Thus the two single-term rows need at least sixteen
twelves in total. The twelve mean--2 sectors supply
at most twelve across all rows, by the literal local
four-entry projection menus. This contradiction closes
the mixed case.

Replay: `python3 rank-six-t8-rank3-hyperplane.py` with
Python 3 and C++20 and the root-bank source alongside it.
