# Two, four and six flips force unpaired short directions at distance 162

These are exact reductions for three remaining flip counts of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
They are not case exclusions or Lean verification.

Write m=37−w for the number of ternary support sites when
the half-distance is 162 and the flip count is w. The
affine evaluation code on that support has dimension nine.
Its nonconstant weights occur in complementary pairs.
For w≤4, each spectral side is of full affine rank by
the local correction-count bound, since neither side
has more than four corrections. In particular each side
has at least eight sites. For w=6, size eight is also
excluded: full rank needs at least seven corrections,
and in deficient rank the only additional count to
consider is six. It would be unpaired on the small side
and is excluded by the earlier
[six-correction local tests](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md).
The smaller short sides are already excluded by the
[local tables](RANK-EIGHT-D162-SIXTEEN-FLIPS-EXCLUDED.md).

A direction with any collapsed pair uses at least one
unordered pair of flips. There are binomial(w,2) such
pairs. If every direction with smaller side at most L
were paired, the number of these directions would be
at most that bound. The exact affine-code enumeration
tests this upper cap together with the binary second
moment and nonnegative integral dual coefficients:

| w | m | Minimum smaller side | L | Cap on directions at most L | Admissible enumerators |
|---:|---:|---:|---:|---:|---:|
| 2 | 35 | 8 | 14 | 1 | 0 |
| 4 | 33 | 8 | 13 | 6 | 0 |
| 6 | 31 | 9 | 12 | 15 | 0 |

Thus each of these three regimes forces an unpaired
direction with smaller side at most the indicated L.
The analogous test for w=8 with minimum side nine and
L=11 retains 75 enumerators under the cap 28, so it does
not yet force an unpaired direction at w=8.

```sh
python3 rank-eight-d162-few-flips-unpaired-moments.py
```
