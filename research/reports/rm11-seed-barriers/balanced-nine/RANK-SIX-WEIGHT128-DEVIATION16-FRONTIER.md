# Deviation sixteen is excluded for rank-six weight 128

The [deviation-fourteen closure](RANK-SIX-WEIGHT128-DEVIATION14-FRONTIER.md)
leaves deviations 16, 18 and 20 in the rank-six
weight-128 residue. At deviation sixteen the low
count m is 16 or 20, and the occupied weight of the
three non-origin rows is 116 − m/2 − 2w, where w is
the flip count.

The packed support census covers all affine ranks
except rank six at zero and one flip, which are not
needed for these exclusions. All supports at most
20 in the covered ranks are as follows.

| Flips | Rank | Ternary support sizes |
|---:|---:|---|
|8|3 or 4|8 at rank 3; 20 at rank 4|
|6|4|16|
|5|4 or 5|20|
|4|4|12|
|4|5|12, 18|
|3|5|16|
|2|4|20|
|2|5|14, 20|
|2|6|14, 17, 20|
|1|5|18|
|0|4|4, 16|
|0|5|10, 16|

In particular seven flips and rank-four one-flip
roots are impossible from ternary support alone.

## Eight flips

The real cap excludes rank four. The only normalized
rank-three root has pure mean −8 off an affine
three-flat Ω, and mean 8 on Ω. The latter forces
the one-low tuple of three tens and one two, so
each projected magnitude there is two. On each
of the seven exterior hyperplanes, every non-origin
row must have at least two terms modulo three,
and its number of terms is even, by the
[rank-three pair-table argument](RANK-SIX-WEIGHT128-DEVIATION8-RANK3.md).
Each exterior direction occurs in four such
hyperplanes. Thus each row has at least four
exterior terms, exceeding the eight surplus lows
when m=16. For m=20 all twelve surplus lows are
used outside Ω, so each row has four exterior terms.
The seven even counts sum to sixteen and each is
at least two, so some exterior plane has four.
Its complement has no exterior low and the relaxed
inside menu {2,6,10}. The previously checked
four-term atlas excludes that complement.

## Exact row exclusions

* Six flips: the 3,420 real rank-four roots give
  five polar-affine orbits. Their support is 16.
  Neither the tight replay nor the four-surplus
  replay admits an individual row.
* Five flips: seven rank-four and thirteen rank-five
  orbits, each with support 20. All tight replays
  fail. This uses the marked Gram lift and exact
  affine mean-profile consolidation from the
  deviation-fourteen calculation.
* Four flips: 117 real rank-four roots in two orbits.
  At both budgets their exact signed replays admit
  no row. The rank-five orbits split into five with
  support 12 and fifteen with support 18. For
  support 18 there are two surplus lows: a clean
  row must exist. Only two orbits permit this row,
  and the full one-tag check excludes both, with
  one candidate row in each. For support 12, the
  four-surplus case has no required small row.
  At eight surplus, at least one row has at most
  two exterior terms. This leaves only one orbit,
  whose exact four-tag replay has no triple of
  weight 98 and surplus eight.
* Three flips: eight rank-five orbits with support
  16. The exact tight and four-surplus joins exclude
  all of them.
* The remaining rank-four branches (zero and two
  flips) also fail the exact joins. The mean cap
  leaves only one orbit each, with support 16
  and 20, respectively.

## Dense split for the remaining full affine rank

The only missing support census is at rank six with
14, 15 or 16 signed spatial positions and at most two
flips. Working with a densest affine hyperplane makes
the full-rank enumeration much smaller. For a support
of size n, its unsigned Walsh spectrum satisfies

    sum over a ≠ 0 of W(a)^2 = 64n − n².

By parity, some nonzero frequency therefore has
absolute coefficient at least 4, 5, or 4 at n=14,
15, or 16 respectively. The denser side contains at
least 9, 10, or 10 support points. Its points must
span that hyperplane: otherwise their affine hull
together with any exterior support point fits a
new hyperplane of strictly larger intersection.
Thus choose six basis points inside the dense
side and one outside. In normalized coordinates
the smaller half has at most 5, 5, or 6 points.

Let A and B be the ternary Fourier support masks
of the two 32-position halves. The Fourier support
of the 64-position root is exactly

    2(|A|+|B|) − 3|A∩B|.

In a corresponding frequency of the two halves,
exactly one nonzero input produces two nonzero
outputs; two nonzero inputs produce one. This
permits exact mask matching instead of testing
every combined set of positions. A smaller half
of size one or three has ternary support 32 or 24
respectively, immediately too large. For three,
the spatial points are affinely independent and
normalizing their signs gives support 24 directly.

The two remaining halves are separately enumerated
with their basis signs fixed positive. Apply the
marked Gram lift and the real cap, as in the
deviation-fourteen closure. For the two-flip case,
the 3,471 matching normalized signed shapes reduce
to four by exact affine maps with an affine sign
character. This reduction checks support and signs
on the entire cube, not merely their signatures.
A character is allowed because it only changes the
normalization used in recovering the flip mask.
Their exact Gram lifts give 31 affine mean orbits:
two of support 17 and 29 of support 20. No orbit
admits the required three-row join at m=20.

One flip gives a single mean orbit of support 15.
The exact zero- and two-tag row checks exclude the
budgets at m=16 and 20. At zero flips the real
profiles give two mean orbits of support 16 and one
of support 19. Their exact joins also all fail.
In particular, the two-flip support-14 and zero-flip
support-10 patterns of the ternary relaxation need
not correspond to actual real roots.

## Remaining rank-five cases

For two flips, fix their relative direction by the
polar group: from the first flip at zero, the second
can be the radical vector or a fixed nonradical
vector. The exact marked-pair census gives 30,520
compatible roots in 53 orbits. The three support-14
orbits fail at both budgets, and the 50 support-20
orbits fail the tight join.

The rank-five one-flip branch gives three mean
orbits of support 18; all fail the two-surplus
join. The rank-five zero-flip branch gives three
mean orbits of support 16. The exact tight and
four-surplus replays exclude them.

This closes deviation sixteen. Deviations 18 and 20
remain open in this residue. These are exact
integer replays, not Lean verification. Replay with
`CXXFLAGS=-march=native python3 rank-six-t16-frontier.py`
on a C++20 compiler with that flag available (or
omit the optional flag for portability).
