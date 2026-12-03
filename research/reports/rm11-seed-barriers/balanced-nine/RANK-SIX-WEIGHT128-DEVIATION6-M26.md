# Weight 128, deviation six: structure of the 26-low case

For the [two-deletion, two-flip deviation-six case](RANK-SIX-WEIGHT128-DEVIATION6.md)
with m=26, the three non-origin V rows must have weights
42, 26, 26. Exactly ten lows lie in the unchanged-mean
hyperplane. This is a necessary condition, not an
exclusion or Lean verification.

Let G be the affine four-flat of changed means -6 and -10,
and H its parallel class of means -14 or -2. The two other
parallel classes form an affine hyperplane C on which the
mean is -8. Each position of ternary support in C contributes
a projected magnitude two, and all others there are six.
Writing r_C for this count in a single non-origin row,
the five-variable pair table g has squared norm 36-r_C.
Its sum is even, since every coefficient of its transform
is even. Its squared norm has the same parity as its sum,
so r_C is even. The zero- and one-term arguments of the
earlier deviation-six calculation give r_C>=2. There are
at most ten lows outside G, and C's low counts equal its
total non-origin ternary occurrences.

For r_C=2, the pair calculation gives support sixteen,
six magnitude-two entries and ten unit entries. Therefore
the spatial row has weight at least 22. If there are exactly
two ternary positions outside G, their quotient directions
must be independent. The two-term lift gives weight 42
when both those coefficients have magnitude two.

## Exclude six or eight C positions in total

When the total C count is eight, its allocation is (2,2,4).
At most two lows are available in H. A changed mean--2
sector needs at least two lows and changes exactly two
rows for low count two. Thus each of the two rows with
r_C=2 either has no extra term (weight 42), or one term
in H (weight at least 38, as below). The third row has r_C=4. Its exact four-term lift has support
20 with four magnitudes two, giving weight at least 24.
This exceeds the total weight 94 in all allocations.

When the total C count is six, all three have r_C=2.
At most four extra ternary occurrences are available in
H. A row with one H addition has weight at least 38:
if all three quotient directions were distinct, a local
four-point lift forces equal magnitudes at all three terms,
which is impossible for two C magnitudes two and an H
magnitude four or eight. Otherwise the two C terms repeat
a quotient direction and agree on half the internal points.
Their magnitude-two coefficient forces two root zeros on
that half, giving weight 22 there; the other half has at
least 16 entries. A row with no H addition weighs 42.
Using these weights and at least 22 on any row, every
allocation exceeds 94 except H additions (0,2,2).

In (0,2,2) both changed H sectors have two lows, giving
one four and one eight in distinct rows. For each row
with two H additions there are four exterior terms.
If both C terms repeat one quotient direction, the two
C terms and two H terms are active on two internal halves.
If these halves agree, all four exterior magnitudes are
equal, impossible. If disjoint, each half acts by one
character, and the two magnitude-two C coefficients force
weight 22 on the C half; the H half contributes at least
20. Otherwise their intersection and both differences
have size four. Let N_B,N_C,N_H be the counts of internal
A zeros in those three four-sets. The magnitudes are
abs(-4-3N_B+6N_C)=2 and abs(-4-3N_B+6N_H)=4 or 8.
Checking N_B,N_C,N_H in {0,1,2,3,4} gives weight at
least 30, from 28-N_B+2(N_C+N_H).
If the C terms have distinct quotient directions, the
H terms repeat a third direction. On their cancelling
half the C terms give a two-term lift; on their agreeing
half use a three-term lift. Then the H magnitudes are
equal and the row has weight at least 42 if both are
four, or at least 26 if both are eight. These bounds
follow from |8-3N|=4 or 8 on the agreeing half, so
N=4 or 0; the C coefficient requires six exceptions
across both halves, giving total weight at least 26+4N.
Mixed four/eight within a repeated H pair is impossible.
In either C configuration the two modified rows together
have weight greater than 52, contradicting the third
row's weight 42.

## The final allocation

All ten exterior lows lie in C. Its allocation is
(2,2,6) or (2,4,4). The first gives two weight-42 rows,
leaving too little weight for a six-term C projection:
the thirty-two projected magnitudes include twenty-six
sixes, already imposing support at least fifteen by
Parseval. In (2,4,4) the first row weighs 42 and the
other two have total weight 52. The exact C four-term
lift census leaves 64 signed lifts, all with support
20 and four double entries. The complementary pair
projection must have sixteen magnitudes four or eight
(over G), and sixteen zero or twelve (over H). At
weights 24 and 28 no lift meets this histogram; at 26
it does. The two rows therefore both weigh 26.

The exact pair histograms further force the weight-42
row to have four eights and eight twelves in the inner
hyperplane G+H, and the weight-26 rows each to have two
eights and two twelves. The alternatives in the replay
would exceed the total eight eights or twelve twelves.
No contradiction is asserted for these final histograms.

Replay with C++20: build `rank-six-t6-rC2-w42.cpp` and
run without arguments; build `rank-six-t6-rC4-inner.cpp`
and run with argument `4`.
