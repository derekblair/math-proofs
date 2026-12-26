# Fourteen flips are impossible at half-distance 162

This excludes fourteen flips in both remaining rank-eight
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The exact checks are not Lean verification. Even counts from
zero through twelve at distance 162 are not decided here.

The ternary support has 23 sites and affine rank eight.
[The short-side check](RANK-EIGHT-D162-FOURTEEN-FLIP-SHORT-SIDE-REDUCTION.md)
excludes every side of size at most six. It is not necessary
to settle the remaining seven-site cases individually.

## Completing the eight-site exclusion

The [full-rank](RANK-EIGHT-D162-FOURTEEN-FLIP-FULL-S8-EXCLUSION.md),
[rank-five flipped](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-FLIPPED-EXCLUSION.md),
[all-correction](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-ALL-CORRECTIONS.md)
and [nonzero-XOR](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-NONZERO-XOR.md)
checks leave rank-six zero-XOR eight-site sides with k=10
or 12. The remaining affine flags, classified in the
all-correction note's scalar replay, have centered spatial
weight w=76, 88 or 112. With p collapsed pairs the
opposite size-15 side has k'=14−p−k and w'=142−3p−w.

The earlier low-count check excludes w=76,k=10,p≥2 and
w=76,k=12,p≥1, and w=88,k=12 for all p. For w=76 or 88
at k=10 with p≤1, run the projected signed-correction check
with the affine phase flag for each of the two signed
shapes per weight and zero or one occupied paired positions.
Neither w=88 shape yields a projected row; neither w=76
shape yields a Walsh sign-pin pass.

For w=88,k=10,p≥2 the opposite pairs (k',w') are (2,48),
(1,45), (0,42). For w=112 the list is:
```text
k=10: (4,30), (3,27), (2,24), (1,21), (0,18)
k=12: (2,30), (1,27), (0,24).
```
Pairs (1,21), (0,18), (0,24) already fail Parseval:
even after adding 3k'+6j' for j' occupied opposite
paired positions, the effective weight is below
[the minimum at 15 spectral sites](RANK-EIGHT-D162-FOURTEEN-FLIP-SIZE8-ALL-CORRECTIONS.md).
For all other pairs in these two lists, a targeted census
of all 1,788,661 normalized unsigned size-15 shapes and
228,948,608 signings gives zero scalar rows. These are
full-affine-rank opposite sides because k'≤4.

The one remaining case is w=76,k=12,p=0. Its opposite
side has two unpaired corrections and centered weight 66.
Here the opposite centered zero set and the opposite
correction locations must lie in the small centered support:
without collapsed pairs a centered zero on either side
requires a nonzero centered value on the other, and at
an unpaired original flip both centered values are nonzero.
The small weight-76 row is a union of 38 cosets of some
one-dimensional period. The full opposite replay has
26,246 scalar-prefiltered rows. At the sign-pin stage it
finds 5,676 placements; the augmented set of opposite
zeros and correction locations needs at least 39 cosets
of every one-dimensional period in 2,784 placements,
and at least 41 in the other 2,892. Thus neither small
shape is possible.

## The code contradiction

Every nonconstant linear direction now has shorter side
size in {7,9,10,11}. Write a,b,c,d for the numbers of these
directions. The 255 nonzero directions and Parseval give
```text
a+b+c+d = 255
81a+25b+9c+d = 256·23−23² = 5359.
```
The binary code formed by evaluating all affine functions
on the 23 sites has dimension nine, since the sites affinely
span dimension eight. It has one word each of weights 0 and
23, and for each nonzero linear direction a complementary
pair of words of known smaller weight. The exact
MacWilliams transform requires a nonnegative integral dual
weight enumerator. After the two moment equations there
are 2,751 possible vectors; the degree-4 constraint leaves
174, degree 6 leaves 45, degree 20 leaves 35, and degree 22
leaves none. Thus no such support exists.

```sh
c++ -O3 -std=c++20 rank-eight-d162-w14-size8-r6-zero-xor.cpp -o /tmp/w14-small-zero
for j in 0 1; do
  for row in '2 88 1 60' '3 88 0 7' '4 76 0 48' '5 76 1 31'; do
    /tmp/w14-small-zero 10 "$j" $row || exit
  done
done
c++ -O3 -std=c++20 rank-eight-d162-w14-size8-r6-zero-opposite.cpp -o /tmp/w14-opp-zero
c++ -O3 -std=c++20 rank-eight-d162-w14-r6zero-opp-geometry.cpp -o /tmp/w14-opp-geom
/tmp/w14-opp-zero 7 4 | /tmp/w14-opp-geom 7
python3 rank-eight-d162-fourteen-flip-code-moments.py
```
