# Eight flips: a residual-code split reduces the pairing search

For the distance-162 eight-flip branch of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
it suffices to rule out a side of size nine or ten with at most one
collapsed pair, and a side of size eleven with no collapsed pair.
This is an exact reduction, not a branch exclusion or Lean proof.

The 29-site support gives a binary affine evaluation code of
dimension nine and minimum distance at least nine. Call a direction
short if its smaller side is 9, 10 or 11. If there are more than 28
short directions, some short direction is unpaired, since the eight
flips contribute only 28 unordered pairs total.

Otherwise there are 75 possible affine weight enumerators by the
[previous moment test](RANK-EIGHT-D162-EIGHT-FLIP-ONE-PAIR-DIRECTIONS.md).
We exclude all 57 among them with a weight-11 word. Puncture the
code on that word's support. The kernel is exactly its span, since
another nonzero word supported there would have weight 9 or 10 and
adding the weight-11 word would contradict minimum distance nine.
The residual is a dimension-eight affine evaluation code on 18 distinct
sites. It has minimum distance at least four: the lighter of a word
and its translate by the punctured word weighs at most the residual
weight plus five in the original code.

For each complementary nonconstant residual word pair of smaller
weight q in 4,...,9, choose a word of weight q. A lift has weight q+j
for some 0<=j<=11, and adding the punctured word gives weight q+11-j.
Fold both by complement in length 29 to get small direction weights
x and y in 9,...,14. This uses each original nonconstant direction
once except the distinguished weight-11 direction. For q=9 either
residual word has the same weight and the count is still in pairs.

Use weights
`a=(2,2,-1,2,-1,2)` on residual types q=4,...,9 and
`b=(-1,2,2,-1,-1,2)` on original types x=9,...,14.
Every allowed column obeys `a[q]+b[x]+b[y]>=0`.
The residual second moment and MacWilliams integrality leave 982
possible full residual distributions; their maximum a-score is 119.
For each of the 57 short-shelf distributions with an eleven, the
remaining original b-score after deleting the distinguished eleven
is less than -119. The displayed inequality is therefore impossible.
The integer-only replay verifies each column, both enumerations,
and the score gap. No optimizer is required.

This leaves 18 short-shelf distributions, all with at least 22
directions of size nine or ten. At most 14 of those directions use
two or more pairs. This proves the stated two-way reduction.

```sh
python3 rank-eight-d162-w8-residual-exact.py
```
