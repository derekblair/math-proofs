# Deviation fourteen is excluded for rank-six weight 128

The [deviation-twelve closure](RANK-SIX-WEIGHT128-DEVIATION12-FRONTIER.md)
leaves even deviations 14 through 20. At deviation
fourteen the low count is 18 or 22, since at least
sixteen lows are required, the total of the deviation
and low count is divisible by four, and it is at most
36. Here w is the number of flips and r is the affine
rank of the distinguished root. The remaining three
rows have total occupied weight 115 − m/2 − 2w.

## Exhaustive ternary support screen

Fix an affine basis and normalize its signs to +1
using an affine character. The total support has size
14−w. Add the other positions one at a time, allowing
both signs. The program represents the ternary
transform by two bitsets, those coefficients with
residue +1 and −1. Adding a character rotates the
three residue classes separately where its sign is
positive and negative. This gives the exact signed
census without constructing a full transform at
each leaf. Only the following support sizes at most
22 occur (an affine rank not listed is impossible).

| Flips | Rank | Ternary support sizes |
|---:|---:|---|
|6|3|8|
|6|4|20|
|4|4|16|
|4|5|22|
|3|4 or 5|20|
|2|4|12|
|2|5|12, 18|
|2|6|21|
|1|5|16, 22|
|0|4|20|
|0|5|14, 20|
|0|6|14, 17, 20|

## Lifting marked signed forms

In ranks five and six, enumerate the alternating
Gram matrix of the normalized affine basis. At rank
five its radical is one-dimensional. Extend the
matrix to six dimensions by pairing the new basis
vector with the first coordinate that is nonzero
on the radical. This is nonsingular. An actual
embedding with a different complement changes
only the affine coordinates used in the ambient
frequency cube, so the selected extension is enough.
The canonical quadratic on the extended basis
uses only the cross terms of that Gram matrix.

Modulo three, doubling a marked coefficient changes
its sign. Hence, if d(x) is the negative-sign bit
of the normalized ternary root and q(x) is the
canonical quadratic value on a support point, the
flip bit is d(x)+q(x)+ell(x) modulo two. Enumerate
the affine character ell in this formula and keep
exactly w marked points. At w=0 the all-positive
basis forces ell=0. At w=1 either ell=0 or it is
the unique affine character that is one at the
single marked basis position. For each marking,
recompute the integer Walsh transform with the
actual (undoubled or doubled) coefficient, apply
the [Gauss phase](RANK-SIX-WEIGHT128-DEVIATION12-LOW-FLIP-SCREEN.md),
and keep only profiles meeting the mean cap.
Compress by explicit affine basis maps as before;
color counts are only a search filter.

## Replayed exclusions

* Six flips: no compatible rank-three root. The
  144 real rank-four roots form one orbit. Only
  m=22 is possible and its two surplus lows imply
  some exterior-clean row. The replay finds none.
* Four flips: six rank-four orbits (3,600 real
  roots) and 24 rank-five mean orbits. At rank
  four the exact signed joins through one or three
  exterior tags cover m=18 and 22; no triple has
  the required weight and low count. At rank five
  all 24 orbits are tight at m=22 and no row survives.
* Three flips: four rank-four and ten rank-five
  mean orbits. Every orbit has support 20, so some
  exterior-clean row must exist. None does.
* Two flips: rank four is excluded at both budgets
  by the required minimum exterior row. Rank-six
  support 21 leaves one surplus low, so every row
  is exterior-clean. The eight affine mean orbits
  admit no row. At rank five support 18 is excluded
  at both budgets. Support 12 is excluded at m=18;
  at m=22 just one of its two orbits survives the
  three-tag minimum-row replay. On that orbit no row
  has at most two exterior terms, using the full ten
  surplus lows. Thus all rows use at least three.
  The combined exterior count is at most ten, so no
  row can use more than four. The exact four-tag join
  checks 13,552 magnitude vectors and finds no triple
  of weight 100 with surplus ten.
* One flip: the 16 rank-five mean orbits of support
  22 have no tight triple. The support-16 orbit
  has no clean row at m=18. At m=22 its six surplus
  lows allow at most three exterior tags. The exact
  signed replay finds 196 vectors but no triple at
  weight 102 and surplus six.
* Zero flips: the rank-four orbit and the six
  rank-five support-20 orbits have no required clean
  row. The rank-five support-14 orbit is excluded at
  m=18 by the minimum-row test. At m=22, its eight
  surplus lows allow at most four exterior tags. The
  15,760 vectors give no triple at weight 104 and
  surplus eight. At rank six, 866,880 sign-compatible
  forms give 216,720 distinct means and just two
  affine orbits, both with support 20. The required
  exterior-clean row does not exist in either orbit.

The exact replays therefore close deviation fourteen.
The rank-six weight-128 residue still allows deviations
16, 18 and 20. This is not Lean verification or a solution
to the full residue or the unrestricted conjecture.
Replay: `python3 rank-six-t14-frontier.py` with Python 3
and a C++20 compiler. `CXXFLAGS=-march=native` enables
hardware population counts on supported compilers.

Independent phase control: `python3 rank-six-t14-gram-control.py`.
