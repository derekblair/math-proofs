# Rank-six weight 144 cannot have deviation four

This excludes deviation four in the rank-six
weight-144 residue of Lou–Xu–Wang Open Problem 1.
It is an exact replay, not Lean verification.
The residue itself remains open.

## Quadratic and scalar cases

Here the quadratic is elliptic on six active
coordinates. A whole radical frequency coset
is active or singular for the half-sum. Normalize
the affine root support using its polar Gram
matrix. For four deletions the support is either
a plane (polar rank zero or two) or an affine
basis of a three-space. The eight alternating
matrices on that three-basis are all tried.
For two flips there is a single nonzero
relative direction. One flip and two deletions
need at least 48 lows modulo three, beyond the
budget of 44.

For each normalized support try the relative
translation of the active quadratic, and all
half-sum root signs on the deleted positions
up to a common sign. At each sector enumerate
the literal four half-sum entries allowed by
its active or singular status. Retain the
reachable triples of total V lows, combined
half-sum cost h0+2h2, and whether there are at
least two singular zeros. Test h0+2h2=92−2m.
Only two ordered V mean profiles survive: four
deletions give −12 on an affine two-flat inside
a four-flat Ω, −4 on the other twelve points
of Ω, and −8 outside; two flips give −12 on
twelve points and −4 on twenty points of an
affine hyperplane Ω, and −8 outside.

A pure −8 exterior hyperplane requires an even
positive number of exterior terms modulo three
in every non-origin V row. For the plane-root
profile there are three such exterior hyperplanes,
counting each exterior point twice. Therefore
each row has at least three exterior terms.
After enforcing these lower bounds, the scalar
cases are m=28,32,36 for four deletions, and
m=40,44 for two flips.

## Two flips

The distinguished U row is zero. At m=44 the
budget h0+2h2=4 and the active mean-zero local
menus imply h2=0 and h0=4. The three non-origin
U spectra have at most 30 ternary terms in
total. Their magnitudes are 0,4,8,12, with at
most two fours in each row. Each U row has
occupied weight at least 14 by complementarity:
its V counterpart has magnitudes at most two
on the twelve −12 sectors, ten on the twenty
−4 sectors, and six on the 32 exterior sectors.
The small-support U atlas finds no row with
at most ten ternary terms under these conditions.

At m=40 the exterior budget is eight. The pure
−8 hyperplane forces at least two rows to have
exactly two exterior tags. Translate the exterior
pair to have a fixed anchor using a shear that
fixes Ω pointwise. Its nonzero displacement has
two orbits: the radical direction of the mean
indicator on Ω, or the other 30 directions.
The replay constructs the stabilizing transvections
and explicitly checks a mean-preserving affine
lift of each; the resulting two orbits cover all
31 differences. The exact row replay gives
three profiles for a row with two exterior tags:

| Magnitude six on Ω | Magnitude ten on Ω | Occupied weight |
|---:|---:|---:|
|0|2|22|
|4|6|30|
|4|10|36|

At least six exterior lows are used across the
three rows, leaving at most two surplus lows
on Ω. Thus the two required small rows both
have weight 22. The third has weight 42, since
the total V weight there is 86. The U weights
would be 42,42,22.

The U local menus at root mean zero use the
following nonzero magnitudes: a singular sector
has one eight (zero zeros), two fours (two
zeros), or none (four zeros); an active sector
has one twelve (zero lows), a four and an eight
(two lows), three fours (three lows), or one
four (four lows). Thus there are at most
28+h0/2+h2=34 ternary terms in total and at most
h0/2+h2=6 fours in any row. Some row has at most
eleven ternary terms. The exact normalized
small-support atlas has no such row of weight
22 or 42. This excludes m=40.

## Four deletions

At m=28,32,36 the surplus is 12,16,20, so
some row has at most four, five, six exterior
tags, respectively. The three exterior halves
occupy the three nonzero classes of the
two-dimensional quotient of Ω. The counts in
these classes have the same parity, and each
pair of counts sums to at least two. The possible
sorted counts for a small row are therefore
(1,1,1), (0,2,2), (1,1,3), (0,2,4), (2,2,2).

To cover exterior tag sets, use shears from the
quotient to Ω, permutations of its three nonzero
classes, and the linear stabilizer of the marked
two-space inside Ω. An affine origin is selected
on that marked plane. With one tag in each of two
classes, the shear anchors them at zero. With
two points in a class, anchor either point
at zero and record their difference. For three
pairs, the sum of the original anchors remains
after the shear; changing anchors adds any of
the three differences and translating in the
marked plane adds its direction space. These
normalizations produce, in the order listed
above, 2, 6, 7, 29 and 27 exact tag orbits.

The signed four-slice replay has no small row
at m=28. At m=32 the minimum exterior count
is at least four, so at least 12 surplus lows
are spent outside Ω. With at most four left
inside, a four-tag row is impossible because
it needs at least five magnitude-six positions
on Ω. Now every row needs at least five exterior
terms, leaving at most one surplus low inside,
but the required five-tag row needs at least
four. This excludes m=32.

At m=36 the small-row atlas contains 12 profiles
of exterior count, number of sixes and tens
on Ω, and occupied weight. Each small row uses
at least four exterior terms, at least three
sixes, and has weight at least 32. The total
occupied weight 92 forces a row with at least
seven exterior terms. There cannot be two:
together with the third row they would use
at least 18 exterior lows, leaving only two
surplus lows inside, inconsistent with that
small row's three sixes. Hence the two other
rows are both in the small atlas.

For each pair of small profiles, the required
total weight and the large row's exterior
count determine its possible counts of sixes
and tens: its weight is
28 + (3×tens + sixes − exterior)/2.
On the twelve −4 sectors inside Ω, the exact
local choices are a singleton ten; two sixes
(cost one surplus); a single six (cost two);
or neither (cost three). The four −12 sectors
are fixed singletons. An integer enumeration
of those choices by their row-count totals
finds no way to allocate the three rows'
sixes, tens, and remaining surplus. This
closes m=36.

Replay with Python 3 and C++20:
`python3 rank-six-144-t4-two-flips.py` and
`python3 rank-six-144-t4-plane.py`.
