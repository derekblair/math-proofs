# The rank-three four-flip root at deviation twelve needs at least 20 lows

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
At equality all three rows have exactly four such terms
and every interior sector is a singleton. Each row then
has four exterior terms on some hyperplane (the seven
counts sum to sixteen and are even and at least two).
Normalize the corresponding four-low pair table. On the
complement the eight Ω magnitudes lie in {2,10} and
every other magnitude equals six. The existing exact
rank-three pair atlas's zero-exterior test excludes even
the relaxed inside menu {2,6,10}. These fourteen roots
therefore require m=24.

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
