# The rank-six weight-128 residue is excluded

This closes the last deviation in the rank-six,
weight-128 residue of the balanced nine-variable
nonlinearity 242 problem of Lou–Xu–Wang. This is an
exact computational exclusion, not a Lean-verified
result or a resolution of the full open problem.

## The last deviation

The lower low-count bound and the weight-128
budget force m=16 when t=20. The total occupied
weight of the three non-origin rows is 110−2w.
There are 20−w support positions and w≤10,
so no spatial affine rank below four is possible.

At rank four the exact signed ternary census
leaves only eight, four, or ten flips. The real
cap excludes ten flips. The eight-flip branch
has one orbit of support 12; its four-surplus
join fails. The four-flip branch has two
orbits of support 16 and one of support four.
The former fail the tight join. At support four,
some row would have at most four exterior terms
because at most twelve surplus lows are available.
The four-tag replay finds no such row.

At rank five the [dense-split method](RANK-SIX-WEIGHT128-DEVIATION18-EXCLUSION.md)
uses ternary support cap eight on the 32-point
span. At rank six the method uses cap sixteen.
The packed root census excludes rank-six roots
with at most thirteen support positions. For
the remaining rank-six shapes, trying each
possible size of the nondense half and using the
exact overlap test covers the full affine rank.
The final zero-flip case alone has 121,525
normalized signed shapes, reduced to seven by
verified affine maps and sign characters. None
can be lifted with zero marked flips.

After the marked Gram lift and the real cap,
the other mean orbits are exactly:

| Affine rank | Flips | Orbits by ternary support |
|---:|---:|---|
|5|1|1 of 16|
|5|2|2 of 12|
|5|3|2 of 14|
|5|4|3 of 10, 48 of 16|
|5|6|9 of 14|
|5|7|7 of 16|
|5|8|2 of 12|
|6|1|1 of 16|
|6|2|3 of 15|
|6|4|7 of 13, 74 of 16|
|6|5|4 of 15|

If the support is Ω, every exterior change
costs at least two surplus lows, so each
row has at most floor((16−|Ω|)/2) exterior
tags. Exact signed Fourier reconstruction
checks all tags in range and the joint local
menus, occupied weight, and surplus. None of
the displayed orbits admits a triple.

Replay: `CXXFLAGS=-march=native python3 rank-six-t20-closure.py`
with Python 3 and C++20 (the compiler flag is
optional).

## Coverage of the residue

* [Zero root deviation](RANK-SIX-ZERO-ROOT-ENDPOINT.md)
  and [deviation two](RANK-SIX-WEIGHT128-HYPERPLANE.md).
* Deviations [four](RANK-SIX-WEIGHT128-DEVIATION4-EXCLUSION.md),
  [six](RANK-SIX-WEIGHT128-DEVIATION6-EXCLUSION.md), and
  [eight](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK4.md).
* Deviation ten ([last zero-flip case](RANK-SIX-WEIGHT128-DEVIATION10-ZERO-FLIPS-EXCLUSION.md)
  and [last two-flip case](RANK-SIX-WEIGHT128-DEVIATION10-RANK3-M26.md)), then
  [twelve](RANK-SIX-WEIGHT128-DEVIATION12-FRONTIER.md), and
  [fourteen](RANK-SIX-WEIGHT128-DEVIATION14-FRONTIER.md).
* Deviations [sixteen](RANK-SIX-WEIGHT128-DEVIATION16-FRONTIER.md),
  [eighteen](RANK-SIX-WEIGHT128-DEVIATION18-EXCLUSION.md),
  and twenty (this report).

The deviation is even, and [the low-count bound](RANK-SIX-WEIGHT128-144-FOURTEEN-DEFECTS.md)
limits it to twenty. Thus the list is exhaustive
for this residue. The rank-six weight-144 and
two rank-eight bent residues remain unresolved
by this work.
