# Deviation twelve is excluded

The [deviation-ten closure](RANK-SIX-WEIGHT128-DEVIATION10-RANK3-M26.md)
leaves even deviations 12 through 20 in rank-six weight
128. At deviation twelve the low count m is 16, 20, or
24. This note gives an exact root census and partial
exclusions, not a Lean proof.

Normalize a root's ternary signs on an affine basis by
translation, a global sign and a character. Choose and
sign the remaining points in the affine span, compute
the centered Walsh transform, and multiply its quotient
support by the size of the remaining frequency fiber.
This is the same finite normalization as in the earlier
root censuses. A feasible ternary support must have at
most 24 points. The exact possibilities are:

| Flips | Affine rank | Possible ternary support sizes |
|---:|---:|---|
|6|3 or 4|24|
|4|3|8|
|4|4|20|
|3|4|24|
|2|4|16|
|2|5|22|
|1|4 or 5|20|
|0|4|12, 24|
|0|5|12, 18, 24|
|0|6|21, 24|

Thus five flips are impossible. At six flips no rank-four
root meets the real mean cap. All 21 surviving rank-three
roots have an exterior hyperplane entirely of mean -8.
At m=24 every low is used in the 24 mandatory sectors,
so the pair projection on that hyperplane is zero modulo
three. Its entries have absolute value at most two and
therefore vanish. This contradicts the required magnitude
six at every direction in that hyperplane.

For three flips affine rank four is the only possible
rank, with m=24. The 21,492 real roots reduce to twelve
polar-affine orbits (ten degenerate-span and two
nondegenerate-span). The exact signed four-slice replay
gives one individually possible magnitude row for one
representative, none for the others. No three rows meet
the literal local magnitude triples and total occupied
weight 96. This eliminates three flips.

For four flips of affine rank four, the 2,376 compatible
real roots reduce to three orbits. The mandatory support
has size 20. At m=20 no exterior ternary position is
possible. At m=24 each row has at most two exterior
positions; if it has two, the two corresponding sectors
cost two each and every interior sector remains a
singleton. The same exact signed prefix replay excludes
even individual rows under either budget. Thus only the
rank-three four-flip case remains for four flips.

## Follow-up exclusions

The [rank-three four-flip screen](RANK-SIX-WEIGHT128-DEVIATION12-RANK3-FOUR-FLIP-MINIMUM.md)
excludes the remaining four-flip cases. The
[low-flip screen](RANK-SIX-WEIGHT128-DEVIATION12-LOW-FLIP-SCREEN.md)
excludes every zero-, one- and two-flip root. Thus every
possibility at deviation twelve is excluded. The
rank-six weight-128 residue still allows deviations
14, 16, 18 and 20. These are exact replays, not a
Lean proof or a solution to the full conjecture.

Replay: `python3 rank-six-t12-frontier.py` with Python 3
and C++20. The four named source files must be alongside
the runner.
