# Deviation ten: four two-surplus branches are excluded

This extends the [corrected root frontier](RANK-SIX-WEIGHT128-DEVIATION10-FRONTIER.md)
after the [corrected deviation-eight closure](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK4.md).
It is a written proof and exact integer replay, not Lean.

The root support size and ternary active set Ω restrict
one flip to affine rank four and four flips to rank three
or four. Both have |Ω|=24, so their only allowed budget is
m=26. Two flips in affine rank four have |Ω|=20; this note
handles m=22 but does not handle m=26. Ten deletions
in affine rank four have |Ω|=16; this note handles m=18
but not m=22 or m=26. Each case treated
here has two surplus lows above the number of mandatory
directions. In particular each V row has at most one
exterior nonzero-modulo-three position. Off Ω a changed
sector needs at least two lows, irrespective of its row
projections.

## The rank-four cases

Use the exact affine groups of the two rank-four polar
span models. As in the deviation-eight proof, all span
maps are checked to extend to symplectic maps of the
ambient six-space. The 3,996 one-flip roots lie in four
orbits, the 288 rank-four four-flip roots in one orbit,
the 2,880 rank-four two-flip roots in five orbits, and
the 60 rank-four pure deletion roots in one orbit.

For each orbit representative enumerate all signed
non-origin V row spectra using the checked slice prefix
tables with literal Y values and the /4 radical transform.
For each row choose no exterior ternary position or any
one such position whose sector permits it. The per-row
low-count lower bound must not exceed two. In the one-flip
case the four representatives have respectively 0, 8, 1,
0 full magnitude vectors. Neither of the latter two
banks can furnish three rows meeting the exact local
magnitude triples and support count, with total surplus
two. The one representative for four flips and all five
two-flip representatives have no admissible individual row.
The same is true of the single pure-deletion representative.

The required sum of the three row weights is 98 for one
flip (154−56), 92 for four flips (154−62), 98 for two
flips at m=22 (156−58), and 104 for ten deletions at
m=18 (158−54).

## Four flips at affine rank three

For each of the 135 normalized roots, check the fourteen
affine planes of the three-dimensional frequency quotient.
Their preimages are affine hyperplanes of the active
six-space. Every root has an exterior hyperplane C with
some mean -8 sectors: 63 roots have all 32 such sectors,
and the other 72 have sixteen, with the rest twelve
mean -2 and four mean -14.

A projected row on C is the Walsh transform of a pair
table in [-2,2]. If its transform is entirely divisible
by three, invertibility modulo three forces the pair
table to vanish. Yet some mean -8 sectors must stay
unchanged under a budget of two additional lows, with
nonzero magnitude-six projection in every row. Thus
each row needs at least one ternary term on C. The
sum over the three rows cannot exceed the two surplus
lows, by the local outside menus. This is impossible.

Thus one and four flips are again excluded, now by the
correctly scaled replay. Combined with the ternary census
only zero and two flips remain at deviation ten, with the
rank-four two-flip case requiring m=26.

Replay: `python3 rank-six-t10-two-surplus.py` using Python 3
and C++20. Keep the three C++ sources alongside it.

## Two flips at affine rank three with 18 lows

This additional case has only eight compulsory lows and
ten surplus lows. The root census leaves four mean
profiles; each has Ω an affine three-flat. The seven
hyperplanes exterior to Ω consist of one all--8 plane
and six mixed planes with means -8 (16), -2 (12), -14
(4). The replay checks this from the pinned root bank.

Use the pair-table norm argument of the
[deviation-eight rank-three proof](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK3.md).
The all--8 hyperplane requires at least two ternary
terms per row, and each row has an even count there
because its five-variable pair table has squared norm
36 minus that count and an even sum. On each mixed
hyperplane all three rows need at least one term, and
at most one row can have exactly one. Otherwise two
one-term rows require sixteen twelves and only twelve
are available. Thus the exterior hyperplanes count at
least 6+6·5=36 terms in total. Each exterior position
belongs to four planes, giving at least nine exterior
terms and at most ten.

No changed exterior sector can have four lows: such a
sector supplies only one term, wasting three when at
least nine terms are needed out of ten lows. Thus each
changed sector contributes either two terms (one of
three row pairs) or three terms (all rows). In the
three-dimensional quotient put Ω at the origin and the
all--8 plane at x₃=1. Enumerate all multisets of three
to five changed sectors at the seven nonzero points,
with the appropriate two- or three-row incidence mask
and a total of nine or ten terms. The exact finite
census finds no pattern meeting the seven plane-count
constraints. Thus this branch needs m≥22.

Replay: `python3 rank-six-t10-rank3-m18.py`.
