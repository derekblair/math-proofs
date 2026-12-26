# Eight flips at distance 162 force eight short directions with at most one pair

This narrows the eight-flip branch of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
in both remaining rank-eight profiles. It does not exclude that
branch and is not Lean-verified.

There are 29 ternary support sites. The [local size-seven
exclusion](RANK-EIGHT-D162-TEN-FLIP-UNPAIRED-DIRECTIONS.md)
still holds at eight flips. For size eight and full affine rank,
the correction count is odd and at least seven. Seven requires
at least two occupied paired sites by the
[local sign-pin tests](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md),
but with eight total flips it permits at most one collapsed pair.
On a deficient eight-site side the only possible correction
counts are six and eight, already excluded by the same local
six- and eight-correction tests used at ten flips. Thus the
smaller weight of each complementary pair is between 9 and 14.

The exact binary second moment and nonnegative integral
MacWilliams coefficients leave 75 affine code enumerators with
at most 28 directions of smaller size 9, 10 or 11. In that
shelf the minimum short-direction count is 22. Enumerators off
the shelf have at least 29 such directions, so the lower bound
of 22 is unconditional under the spectral hypotheses.
There are only 28 unordered pairs of eight flips in total, and
each collapses in exactly one direction. At most 14 directions
can therefore use at least two pairs. At least eight of the
short directions have at most one collapsed pair.

```sh
python3 rank-eight-d162-eight-flip-one-pair-moments.py
```
