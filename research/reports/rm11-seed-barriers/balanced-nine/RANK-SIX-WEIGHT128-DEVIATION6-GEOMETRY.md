# Weight 128 at deviation six: only thirty lows remain

The [weight-128 deviation-six reduction](RANK-SIX-WEIGHT128-DEVIATION6.md)
left the two-deletion, two-flip root with m=26 or m=30.
The [26-low weight calculation](RANK-SIX-WEIGHT128-DEVIATION6-M26.md)
reduced m=26 to three spatial row weights 42,26,26 and
C-low counts 2,4,4. This note rules that case out and
also excludes all fourteen surplus lows being in C when
m=30. The remaining deviation-six profiles are not solved.
These are exact replays, not Lean verification.

## The geometry missing from the 26-low histogram

Here C is the affine frequency hyperplane of mean -8; its
complement is the union of the two parallel four-flats
G and H. All G sectors have exactly one low and all H
sectors have none. Thus in each non-origin row the
coefficients of the inside hyperplane G+H have magnitude
four or eight precisely on G, and zero or twelve precisely
on H. In particular the *locations* of magnitudes zero
or twelve must make up an affine hyperplane of G+H,
not just an arbitrary sixteen-element set.

Use either of the weight-26 rows. The four C lows give
a five-variable pair projection g with magnitude two
at those four locations and six elsewhere. The exact
normalized lift census yields 64 signed tables: each has
20 occupied entries, four of magnitude two. The complementary
pair projection consists of arbitrary signs on the 16 unit
entries of g, zero on its four double entries, and one
entry of magnitude two at an available zero of g.
Its Walsh spectrum has the required counts two eights
and two twelves. The new replay checks the affine
hyperplane condition on the zero/twelve positions, in
addition to the magnitude counts. None of the 1,572,864
normalized complementary tables meets this condition.

## Thirty lows: not all fourteen surplus lows are in C

If all fourteen surplus lows are in C, the same G/H
geometric condition applies. The non-origin weights sum
to 92; the G eights count eight in total and the H twelves
count twelve. With an even C-low count of at least two
in each row, the possibilities are (2,2,10), (2,4,8),
(2,6,6) and (4,4,6). The first has two weight-42 rows,
leaving less energy than the 26 exterior magnitudes six
in the third.

Let k be the inside pair table of a row, paired with the
outside table g. On the affine hyperplane H in its frequency
space, the Fourier coefficients of k are zero or twelve.
Thus the projection onto H is the Fourier transform of
another spatial pair sum or difference that is zero modulo
three. For its nonzero direction p, the support of k must
be invariant under translation by p.

Write O for the unit entries of g, D for its double
entries, and Z for its zeros. Then k must have unit
magnitude on O, vanish on D, and be zero or double on Z.
A p-pair from O to D is forbidden. A p-pair from O to Z
forces a double entry there and contributes exactly one
magnitude-twelve position after Parseval: the pair
projection is of magnitude three. Other occupied pairs
on H have projection zero. Thus the count c of twelves is
|O intersect (Z+p)|. If c is positive it is even and at least
four, by uncertainty of the four-variable signed pair
projection with Walsh magnitudes zero or four. A Z-to-Z
pair can add either zero or four to the row weight.

For every normalized outside lift with 2,4,6 or8 lows
and every p, enumerate these necessary weights and the
eight count b in G, obtained from the energy identity
4*weight=88-2*r_C+3b+9c. The exact replay finds no
candidate with two C lows and b<=8. For four C lows
the only tuple (weight,b,c) is (32,4,4); for six C lows
it is (34,2,6). Therefore (4,4,6) already exceeds the
total available support. This rules out the all-C case.

Replays with C++20: build `rank-six-t6-m26-geometry.cpp` and
run with argument 4; run `python3 rank-six-t6-m30-pair-masks.py`
to regenerate the other pair-mask census.
