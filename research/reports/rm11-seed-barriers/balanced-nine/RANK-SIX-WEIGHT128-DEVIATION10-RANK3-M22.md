# Deviation ten at affine rank three needs 26 lows

This excludes m=22 in the two-flip branch of affine rank
three. The [minimum-budget proof](RANK-SIX-WEIGHT128-DEVIATION10-TWO-SURPLUS.md)
excludes m=18 and gives the seven exterior hyperplanes:
one all--8 (C₀), and six mixed with sixteen means -8,
twelve -2 and four -14. The active support is a three-flat
of size eight. This is an exact replay, not Lean verification.

Each mixed hyperplane needs at least six ternary terms
across its three rows. To prove the improvement from
five, the only possible five-term pattern is (1,2,2):
every row has a term, and two singleton rows already
contradict the [twelve-count bound](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK3.md).
A row with two terms has its pair-table support confined
to an affine spatial half, so its spectrum magnitudes are
periodic under the difference of the two low frequencies.
An untouched magnitude six forces that period to preserve
the mean--8 half within the mixed hyperplane. Thus the
two anomalies have the same magnitude and lie in the same
half. After modulation the spatial pair table on its
sixteen sites is 1−3 times a double-site indicator. The
two low magnitudes are |16−3d|, where d is the double count,
and its squared norm is 16+3d. Parseval gives the required
number of twelves: four for two magnitude-twos (in the
mean--8 half), two for two magnitude-fours, four for two
magnitude-eights. For the latter two possibilities, the
mean--2 half loses at least one possible twelve. Hence
(1,2,2) cannot fit in the budget of twelve twelves: the
singleton row needs at least eight, and the two-term rows
either need more than four together or both reduce the
available twelve.

Counting the seven hyperplanes, each exterior direction
occurs four times, so there are at least eleven exterior
ternary terms. Enumerate the exterior changed sectors in
the seven quotient groups, with cost budget fourteen.
The replay tests 2,473,838 multisets whose term count is
at least eleven. It uses the singleton and two-term norm
bounds above, and for three terms it uses that the ternary
inverse is nonzero at 24 sites (three affinely independent
terms). A changed mean--2 sector removes a twelve. The
resulting 94 multisets have these row counts
(C₀ terms, complementary exterior terms), sorted:

* ((2,2),(2,3),(2,3)): 36.
* ((4,0),(4,0),(6,0)): 30.
* ((2,3),(2,3),(4,0)): 18.
* ((4,0),(4,1),(4,1)): 9.
* ((4,0),(4,0),(4,0)): 1.

In all but the first case a row has four C₀ terms and
clean complementary exterior. The existing four-low
pair atlas lists all 64 odd/zero mask pairs of its
projected table g. The complementary k table is unit
on odd sites, zero on double sites, and optional double
on zero sites. Its centered ternary inverse is periodic
on cosets of the annihilator of Ω. Enumerate all 155
two-spaces and all allowed constant residues. The 8,192
tables cannot meet even the relaxed complementary
magnitudes {0,4,8} on Ω and {0,12} outside.

In the first case choose a row with two C₀ terms. Its
projected g has a sixteen-site half support with six
double sites; the six-set is normalized by the
[XOR-zero argument](RANK-SIX-WEIGHT128-DEVIATION8-RANK4.md).
Its k table has two or three exterior terms. All fourteen
surplus lows are used outside, so Ω stays singleton.
On each spatial coset add the two or three specified
signed exterior characters to the arbitrary constant
residue, and lift through the unit/zero/optional-double
constraints. Exact inversion checks 15,360 and 359,040
tables for the two term counts. None has magnitudes
{4,8} on Ω and at the exceptional positions and {0,12}
on other exterior positions.

Replay: `python3 rank-six-t10-rank3-m22.py` with C++20.
