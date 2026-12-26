# Fourteen flips at distance 162 forbid a full-rank eight-site side

In the two remaining rank-eight profiles for
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
half-distance 162 and fourteen flips give 23 ternary sites. This
note excludes every direction whose eight-site side affinely
spans dimension seven. Deficient eight-site sides and shorter
sides are not excluded here. The check is exact, not Lean-verified.

A full-rank eight-site side is a signed affine basis. After
normalizing all eight signs to positive its centered spatial
weight is 85. The local peak and five-term arguments in the
[23-site reduction](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md)
exclude fewer than seven correction sites; parity forces odd
small count k. Thus k is 7, 9, 11 or 13. When k=7, the unpaired
and one-paired local checks require at least two occupied
paired sites, hence p≥2 total collapsed pairs.

The opposite side has 15 spectral sites, centered spatial
weight w'=128+14−3p−85=57−3p, and correction count
k'=14−p−k. In particular 0≤k'≤5. That side has full affine rank
by the earlier local result for odd counts or counts at most four.
Enumerate it using the
[affine-basis exchange normalization](RANK-EIGHT-D164-FINAL-EXCLUSION.md).
For every retained weight, p=(57−w')/3 is uniquely determined,
and the signed correction cut replay allows zero through
min(p,k') occupied paired positions. Their signs are free before
testing the quadratic Walsh pins. On unpaired positions the
inverse signs are forced. The scalar prefilter uses only the
necessary parity with linear part given by spatial support XOR.

There are 1,788,661 unsigned representatives and 228,948,608
signed rows, with the following exact replay counts. Every other
eligible count/weight target has zero prefiltered rows.

| k' | w' | Prefiltered shapes | Scalar corrections | Rank-six phases | Pin passes |
|---:|---:|---:|---:|---:|---:|
| 3 | 51 | 60 | 0 | 0 | 0 |
| 3 | 57 | 207 | 1656 | 1656 | 0 |
| 4 | 48 | 13 | 0 | 0 | 0 |
| 4 | 54 | 144 | 0 | 0 | 0 |
| 5 | 51 | 60 | 2864880 | 2793600 | 0 |
| 5 | 57 | 1412 | 373876 | 321664 | 0 |

```sh
c++ -std=c++20 -O3 rank-eight-d162-fourteen-full-s8-opp15.cpp -o /tmp/w14-side-shapes
c++ -std=c++20 -O3 rank-eight-d162-fourteen-full-s8-opp15-cuts.cpp -o /tmp/w14-side-cuts
/tmp/w14-side-shapes 7 5 > /tmp/w14-side.in
/tmp/w14-side-cuts 7 < /tmp/w14-side.in
```
