# Ten flips at distance 162 force three unpaired short directions

In the ten-flip case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
there are at least three unpaired directions with smaller
spectral side of size nine or ten. This is an exact
reduction, not an exclusion of the case or Lean verification.

The support now has 27 sites. The same
[short-side table](RANK-EIGHT-D162-SIXTEEN-FLIPS-EXCLUDED.md)
excludes sizes at most seven at every correction count
at most ten. At size eight, for deficient affine rank
the local six- and eight-correction arguments apply with
the smaller pairing caps. The only higher possible count
is ten, which leaves no paired positions. The local
zero-XOR and nonzero-XOR replays from the
[twelve-flip proof](RANK-EIGHT-D162-TWELVE-FLIP-EIGHT-SITE-EXCLUSION.md)
give zero pins for those unpaired ten-correction shapes.

At full affine rank the only remaining counts are seven
or nine. Seven corrections need at least three occupied
paired sites, and the earlier sign-pin passes at three
occupied pairs have upper opposite correlation at most 14.
For nine corrections there is at most one collapsed
pair. Any earlier upper-budget obstruction at twelve
total flips still applies when ten flips are used, as
the necessary upper budget increases by four for the
same k and total paired count p. Thus only the 135
zero-occupied-pair rows with upper correlation 26 need
another check. The opposite now has m'=19 spectral sites.
The new replay checks these rows with corrected threshold
2k+4+4p and exact opposite radical means for both p=0
and p=1. Neither count has any opposite mean matches.
This completes the eight-site exclusion.

The binary affine code now has smaller complementary
weights in {9,10,11,12,13}. The exact second moment and
nonnegative integral dual constraints leave 770 candidate
weight enumerators. Each has at least 48 directions
of smaller weight nine or ten. But there are only
binomial(10,2)=45 unordered flip pairs, and each pair
collapses in exactly one direction. Thus at least three
of these short directions are unpaired.

```sh
c++ -O3 -std=c++20 rank-eight-d162-w10-full-s8-means.cpp -o /tmp/w10-s8
/tmp/w10-s8 9 0
python3 rank-eight-d162-w10-length27-moments.py
```
