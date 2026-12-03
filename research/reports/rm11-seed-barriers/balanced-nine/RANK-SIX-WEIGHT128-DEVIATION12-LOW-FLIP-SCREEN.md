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
|0|4|12|m=16 and 20 impossible|
|0|4|24|m=24 impossible|
|1|4|20|m=20 and 24 impossible|
|1|5|20|m=20 impossible; one of five orbits also excluded at m=24|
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
Likewise, at rank five and one flip with four surplus
lows some row has at most one exterior term; this
leaves four of the five orbits. At rank five and two
flips there are only two surplus lows, so at most one
exterior sector can change and it can affect only
two rows modulo three. A completely clean row must
exist. None of the fifteen representatives admits one,
even with the full interior menus.

Replay: `python3 rank-six-t12-low-flips.py`, with
Python 3 and C++20. Other lower-flip ranks and the
remaining parameter cases are not resolved by this note.
