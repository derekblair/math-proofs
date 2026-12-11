# Rank-three four-flip roots at deviation twelve are impossible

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
the three rows, too many for m=16. ## Mixed roots at m=20

Let H be the exterior hyperplane consisting of 24 means
−2 and eight means −14. In quotient coordinates put Ω at
zero and H at the four positions with high bit set. The
other three nonzero quotient positions are pure mean −8.
Represent each changed exterior sector by its quotient
position, the set of rows in which it has a nonzero Walsh
coefficient modulo three, and its low cost. The possible
events are pairs and triples of rows at either type,
costing two and three, plus the singleton at mean −2
costing four. The replay relaxes any capacity constraint
within quotient positions. Total cost is at most twelve.

Use the mixed-plane lower bounds on the number of
magnitude-twelve coefficients from the deviation-ten
proof. In H itself, a row with one term has spatial norm
32+3d, with anomaly magnitude |32−3d| in {4,8}; it
needs at least twelve magnitude-twelve coefficients by
Parseval. With two terms its norm is 16+3d and both
anomaly magnitudes are |16−3d| in {4,8}, so it needs
at least six. With three terms the spatial support is
24 and the three anomalies contribute at most 192 to
the spectral squared norm, so it needs at least four.
Each changed H sector removes one available twelve.
These are necessary bounds only.

The resulting exact census of 562,821 relaxed templates
leaves 575 patterns. In 574 of them every row has zero
ternary terms on H. In that case each H projection is
zero modulo three and so vanishes pointwise in the
spatial pair table (entries in [−2,2]). At every mean
−2 sector the resulting (0,0,0) triple is impossible.
The remaining pattern requires each of the three rows
to have four anomalies on H and zero elsewhere outside
Ω. The twelve terms spend all twelve surplus lows, so
Ω is singleton.

## Exact pair-table replay

Normalize the eight mixed roots by moving Ω to the
origin and ordering the quotient as two parallel copies
of the same two-space, with H the second copy. There
are two distinct ordered mean profiles. Write k,g for
the projected pair tables on the two halves. The ternary
Walsh support of k is exactly Ω (eight magnitudes in
{2,10}), whereas g has four terms at mean −2. Enumerate
both ternary spectra; the global sign and a spatial shift
in the split direction allow fixing the first sign in
each half independently. Take the centered inverse
modulo three, which in 32 positions only differs from
the unnormalized sum by a common sign. This does not
change the test, since all spectra are enumerated up to
global sign separately.

At each site the parities of k and g must agree, and
|k|+|g|≤2, as these entries are sums and differences of
two ternary entries. With residues G,B for g,k, the
unique lift for g is G if B is nonzero and −2G otherwise;
the lift for k is symmetric. Check the signed integer
Walsh transforms against the literal local menus. This
tests 10,881,024 candidates at each of the two profiles;
none supplies even one row.

## Closing the mixed roots at m=24

The same quotient incidence calculation can retain
which row carries magnitude eight at a two-low mean−2
sector. Its other marked row carries four. Three-low
and four-low changes have only magnitudes four. Thus
the census records the quotient position, affected
rows, the possible row carrying eight, and exact cost.
The budget is sixteen. Cap each quotient position by
the number of sectors it can modify (eight at the pure
positions and six at the mixed positions).

For every exterior plane, a row with zero, one or two
ternary terms has an exact number of twelves, or is
ruled out by its magnitudes. In mixed planes the
one-term count is ten for a pure term, eleven for a
four and eight for an eight. The two-term count is
four for two pure terms, two for two fours or four
for two eights: the two frequencies must be in the
same half with equal magnitudes. In H the zero-term
count is zero, the singleton count is fifteen for
four or twelve for eight, and the two-term count is
six for fours or eight for eights. These numbers
are the preceding Parseval calculations before
dropping the anomaly magnitude. The three-term
bound uses spatial support at least 24 and its
actual marked magnitudes. For larger term counts
use the trivial bounds between zero and the number
of available twelves. Require that the exact number
of available twelves lies in the sum of the row
intervals, not just above their lower endpoints.

Every exterior position is in four planes and the
six mixed planes each need at least six terms, so
check all templates with at least nine terms. Of
184,964,800 such relaxed templates, 42,951 survive
in 76 profiles. For any surviving template the row
with the fewest exterior terms has one of twelve
admissible pairs (terms on H, exterior terms elsewhere);
all such pairs have at most five terms. The exact
four-slice replay processes all twelve types and
both ordered mean profiles. The only possible least
row type is (2,3), with 1,152 distinct magnitude
vectors per profile. Every one of them has three
magnitude-six coefficients on Ω.

The least exterior count would therefore be five,
so the three rows use at least fifteen surplus lows
outside Ω. At most one surplus low remains on Ω,
where each magnitude-six coefficient requires an
extra low above the mandatory singleton. The three
magnitude-six coefficients are in distinct sectors of
the selected row. This contradiction excludes m=24.

This closes the four-flip branch using exact integer
replays; it is not Lean verification. Replay with
Python 3 and C++20:
`python3 rank-six-t12-rank3-minimum.py`.
