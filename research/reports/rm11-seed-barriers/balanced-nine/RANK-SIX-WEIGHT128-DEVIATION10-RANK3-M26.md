# The two-flip rank-three branch is impossible at 26 lows

This closes the last two-flip branch at deviation ten.
The [22-low argument](RANK-SIX-WEIGHT128-DEVIATION10-RANK3-M22.md)
and its predecessor cover smaller budgets. Along with
the [ten-deletion exclusion](RANK-SIX-WEIGHT128-DEVIATION10-ZERO-FLIPS-EXCLUSION.md)
this closes deviation ten for rank-six weight 128.
The checks use integer arithmetic, not Lean.

For each of the four normalized roots, an exterior
hyperplane C has 32 mean--8 sectors. In its complement
the active three-flat G has two sectors of mean -10
and six of mean -6. Each of the three other cosets
has two means -14 and six means -2. The exact mean bank
verifies these assertions and gives a hyperplane in each
case. With only 18 surplus lows the three non-origin V
rows have at most 18 exterior ternary terms in total.

## Exact low-count row atlas

As before, a row with c terms on C has c≥2 even. For
total exterior count at most six we need only enumerate
c=2,4,6 with complementary exterior count e≤6−c.
On C the row is the Walsh transform of a pair table g
in [-2,2], with spectral magnitudes two at c positions
and six elsewhere. Its squared norm is 36−c. Enumerate
all normalized signed ternary support sets of size c,
and lift the centered inverse at its nonzero locations:
switch a unit to minus twice that unit at exactly the
number of sites required by the norm. Keep precisely
the lifts with the required integer magnitudes. For c=2
the resulting double mask is the canonical six-set, as in
the [earlier XOR-zero argument](RANK-SIX-WEIGHT128-DEVIATION8-RANK4.md).
For c=4 and c=6 the replay uses every normalized odd and
zero mask from the finite atlas.

The complementary pair table has unit magnitude on the
odd mask, is zero on the double mask and can be zero or
double on the remaining sites. Modulate to make the
image of G a linear three-space. Projecting its Fourier
spectrum modulo three, the contribution from G is
constant on the cosets of the two-dimensional spatial
annihilator. The e exterior terms contribute e specified
signed characters; enumerate all locations and relative
signs and lift the centered sum by the three site rules.
The exact integer transform must have magnitudes
{0,4,8} on G; outside, it has {4,8} at its e exceptional
positions and {0,12} otherwise. In an exterior coset
at most six locations can be nonzero. There are at most
six G eights, since only the mean--6 sectors can
contribute one.

The finite census leaves 17 row profiles. Every one
has five or six exterior terms and at least one G zero.
Those with five exterior terms have at least two G
zeros. Therefore every required row has at least five
exterior terms, including any row outside the atlas.
If a row had seven or more, the total is at least 17.
At least two other rows are within the atlas. At total
17 they both have five terms, requiring at least four
G zeros, and at total 18 there is at least one G zero.
Neither is possible: at most one or zero surplus lows,
respectively, remain for G, and each such low can add
at most two G zeros. Thus every row is in the atlas.

## Final count

The three non-origin rows weigh 96 in total (154 minus
58 in the distinguished row). Only four triples from
the atlas have this total weight. At a mean--2 sector
two, three or four lows give respectively two, three
or one exterior ternary terms and no twelve, whereas
an unchanged sector contributes one twelve. At most
18 surplus lows are available including the C ones.
No weight-96 triple has the required counts of exterior
ternary terms and twelves within this surplus budget.
No constraints on the complementary U half are needed.

Replay: `python3 rank-six-t10-r3-m26.py` with Python 3
and C++20, and the named root and row atlas sources.
