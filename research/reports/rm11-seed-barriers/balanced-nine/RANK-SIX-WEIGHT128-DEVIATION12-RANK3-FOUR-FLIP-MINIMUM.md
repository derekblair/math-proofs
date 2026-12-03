# Only the mixed rank-three four-flip roots survive at deviation twelve

The [frontier](RANK-SIX-WEIGHT128-DEVIATION12-FRONTIER.md)
leaves 22 real roots with four flips and affine rank three.
All have an active three-flat Ω of size eight. The exact
mean bank and quotient planes give two families.

For fourteen roots every exterior sector has mean -8 or
4. These two means have identical literal local projection
menus, with magnitude six everywhere if unchanged and one
magnitude-two projection per low otherwise. On each of the
seven exterior hyperplanes each row needs an even count of
at least two (the [pair-table argument](RANK-SIX-WEIGHT128-DEVIATION8-RANK3.md)).
Since each exterior position is counted four times, each
row needs at least four exterior terms. Thus m≥20.
Throughout m≤24 the three exterior counts sum to at
most m−8≤16, since every point of Ω needs at least one
low. Thus some row has e equal to four or five. Its
seven even plane counts sum to 4e and are each at least
two, so some plane C has exactly four. The complementary
hyperplane has at most one exterior term of magnitude
two, with magnitude six on its remaining exterior
directions. On Ω the exact menus at means −12 and −4
give magnitudes in {2,6,10} even when more than one
low is allowed. The existing exact rank-three pair atlas
excludes both the zero- and one-exterior cases with
this inside menu. This eliminates all fourteen roots
at every allowed m.

For the other eight roots, six of the exterior
hyperplanes have sixteen means -8, twelve means -2 and
four -14. Each needs at least six terms summed over all
rows, by the mixed-plane norm bound in the
[deviation-ten proof](RANK-SIX-WEIGHT128-DEVIATION10-RANK3-M22.md).
The remaining exterior hyperplane need not be used:
the six mixed ones already count at least 36 terms,
so there are at least nine exterior positions across
the three rows, too many for m=16. These eight roots
still allow m=20 or 24.

Replay: `python3 rank-six-t12-rank3-minimum.py`.
These are exact necessary-condition replays, not Lean
verification.
