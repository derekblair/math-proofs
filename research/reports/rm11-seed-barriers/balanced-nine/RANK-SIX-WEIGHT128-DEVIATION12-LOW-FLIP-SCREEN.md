# Deviation twelve: exact exclusions for zero, one and two flips

This is part of the [deviation-twelve frontier](RANK-SIX-WEIGHT128-DEVIATION12-FRONTIER.md)
for balanced nine-variable nonlinearity 242. It checks
necessary conditions using exact integer replays, not Lean.

Here w counts flipped entries of the distinguished row,
r is the affine rank of its deviations, m is the low
count, and Ω is the ternary support of its transform.
The only budgets below are m = 16, 20 and 24, with
m at least |Ω|. The occupied weight for the other
three rows is 114 − m/2 − 2w.

| w | r | Ω size | Replayed restrictions |
|---:|---:|---:|---|
|0|4|12|m=16, 20 and 24 impossible|
|0|4|24|m=24 impossible|
|0|5|12|m=16, 20 and 24 impossible|
|0|5|18 or 24|all budgets impossible|
|0|6|21 or 24|all budgets impossible|
|1|4|20|m=20 and 24 impossible|
|1|5|20|m=20 and 24 impossible|
|2|4|16|m=16, 20 and 24 impossible|
|2|5|22|m=24 impossible; smaller counts are below |Ω||

The rank-four atlas gives 201, 528 and 1,800 compatible
roots at zero, one and two flips after moving a root
position to the origin. The same polar-affine action as
in the frontier gives three, one and three representatives,
respectively. Thus all rank-four one-flip roots are gone.

For rank five and one or two flips, translate a marked
position to the origin. The exact group computation
shows the stabilizer of zero has two orbits on a second
marked point, with representatives 1 and 16 (the latter
is the radical direction). For one flip, keep 0 fixed;
for two, keep either marked pair {0,1} or {0,16}.
Enumerate all remaining deletion positions in the
normalized five-dimensional span, check affine rank,
the real mean cap and ternary support. In the normalized
cases 44,259,072 and 11,615,760 roots are tried, with
5,120 and 7,410 surviving. Extending the computed
span isometries into the ambient polar space and
applying the induced affine reindexing covers these
banks with five and fifteen representatives.

The signed four-slice and two-slice replays use the
literal local Walsh magnitudes and invert the slice
columns, enforcing integrality and ternary entries in
the spatial rows. With zero or four surplus lows, a
full four-slice join checks each of the three rows,
total occupied weight and the exact surplus. At four
surplus a row can have at most two exterior terms:
if two, both modified exterior directions cost two
and all other directions stay at their minimum low
counts. The single surviving rank-four one-flip
orbit has 48 individually possible magnitude vectors
at m=24 but no valid triple.

For an individual row with at most eight surplus lows,
at most four exterior sectors can change, because an
exterior change costs at least two lows. At four exterior
terms all modified sectors cost exactly two and the
other sectors stay at minimum. Replay all four-tag cases
for the three rank-four two-flip orbits at m=24. The
full join finds no triple of occupied weight 98 with
exact surplus eight among 10,212, 7,119 and 256
individually possible vectors. This eliminates rank-four
two-flip roots entirely.

At eight surplus lows some row has at most two
exterior terms, since each such term consumes at
least one surplus low. The relaxed replay allows
the full remaining menus and checks only whether
this row can exist. It excludes the rank-four zero-flip
orbit at m=20.
At rank five and one flip, the two-slice join pools
centered ternary transforms by quotient support. At
m=24 it checks every possibility with zero, one or
two tagged exterior sectors, using the exact tight
menus when two sectors spend the entire budget. The
five orbits give 42, 84, 32, 72 and zero distinct
magnitude vectors. No triple has aggregate occupied
weight 100 and surplus four. This rules out all one-flip
roots at deviation twelve. At rank five and two
flips there are only two surplus lows, so at most one
exterior sector can change and it can affect only
two rows modulo three. A completely clean row must
exist. None of the fifteen representatives admits one,
even with the full interior menus.

## Closing the rank-four zero-flip orbit with support 12

At m=24 only twelve surplus lows are available, so
some row uses at most four exterior terms. Every
exterior sector has mean −8 or 4, and either menu
has one exterior term per low. The complete
four-slice replay with up to four tags gives 222,208
individual magnitude vectors. Each has exactly four
exterior terms. The only vectors without any
magnitude six on Ω have occupied weight 46 and a
magnitude ten at every point of Ω.

Thus every row has at least four exterior terms, and
all three have exactly four since the total is at
most twelve. Every surplus low is used outside Ω,
so there can be no magnitude six on Ω. Each row
would then have occupied weight 46, contradicting
aggregate weight 102 (or the singleton menu on Ω).
This excludes the final rank-four zero-flip orbit.

## Zero flips, affine rank five or six

In rank five the normalized root census gives 125,352
compatible roots and fifteen orbits: one each with
support 12 and 18, and thirteen with support 24. The
two-slice join excludes the support-24 orbits directly.
At support 18 the two possible surplus budgets are
two and six; some row has zero or at most two exterior
terms, respectively. Both exact row tests are empty.
At support 12, budgets four and eight imply some row
with at most one and two exterior terms, respectively.
Again both row tests are empty. At m=24 at least one
row must use at most four exterior terms. A four-slice
split with five projected active directions checks all
294,204 tag sets (335,327,280 exact partial extensions).
No row survives even with the full interior menus.
This eliminates the final rank-five zero-flip orbit.

For rank six, normalize an affine basis of deleted
positions to zero and the six coordinate vectors.
The centered ternary form allows fixing their signs
by a character and global sign; the additional five
positions must then have support 21 or 24. This gives
56 and 1,435 signed forms, respectively.

Let G be the alternating polar Gram matrix on that
basis. The quadratic q_G contains only cross terms,
and therefore vanishes on all seven affine-basis
points. Its values on the five remaining points
must match the enumerated signs. Every actual basis
yields one of the 13,888 nonsingular alternating
matrices, all of which are tried. Let W be the ordinary
Walsh transform of the normalized signed root, let
s be the sign of the Gauss sum of q_G, and write a for
the ordinary frequency coordinate. The reindexed
real mean is

    −8 + s (−1)^q_G(G⁻¹a) W(a).

Indeed, replacing the actual quadratic on the chosen
basis by q_G adds a linear form B_G(v,·). Translation
by v in the polar frequency variable removes that
form from the sum, leaving the constant sign
(−1)^q_G(v), equivalently the Gauss sign relative to
the original hyperbolic quadratic. The separate
Gram-phase control reproduces the reindexing at
8,192 frequencies from 128 explicit bases.

The census gives 598,080 sign-compatible forms before
the real mean cap and 170,660 distinct ordered profiles
after the cap. Profile compression uses affine
hyperplane color counts only as a filter. Every
discarded profile is verified equivalent to a retained
one by constructing an actual affine basis map and
checking all 64 means. Affine relabeling in frequency
preserves ternary realizability and occupied weights:
a linear change permutes spatial coordinates and a
frequency translation multiplies them by a character.

There are five representatives. Choose a quotient by
a two-space minimizing the number of fibers hit by Ω,
and use the four-slice replay. A fiber is active when
any of its four frequencies belongs to Ω. The four
support-24 representatives have zero surplus. The
support-21 representative has three surplus lows,
so any row has at most one tagged exterior sector.
None of the five cases admits even one row.

Replay: `python3 rank-six-t12-low-flips.py`, with
Python 3 and C++20. The rank-six phase control is
`python3 rank-six-t12-r6-gram-control.py`.
All zero-, one-, and two-flip roots are excluded.
