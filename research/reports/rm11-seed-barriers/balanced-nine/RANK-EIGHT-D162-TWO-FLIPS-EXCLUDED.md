# Two flips are impossible at rank-eight half-distance 162

The two-flip branch in both remaining profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
is excluded by exact checks and a written reduction, not Lean.

With 35 ternary sites the
[affine-moment argument](RANK-EIGHT-D162-FEW-FLIPS-FORCED-UNPAIRED.md)
forces a direction of smaller side size at most 14 with no
collapsed pair. The same local full-rank and absolute-peak
arguments as in the
[four-flip exclusion](RANK-EIGHT-D162-FOUR-FLIPS-EXCLUDED.md)
exclude sizes through nine. Apply its signed affine-basis
normalizer, correction cuts, rank and pin checks, and exact
opposite radical-mean obstruction with only two flips and
opposite spectral size 35 minus the smaller size.

| Smaller side | Unsigned support forms | Signed rows | Scalar-prefilter rows | Opposite mean passes |
|--:|--:|--:|--:|--:|
| 10 | 17 | 68 | 8 | 0 |
| 11 | 104 | 832 | 36 | 0 |
| 12 | 1,131 | 18,096 | 1,147 | 0 |
| 13 | 13,201 | 422,432 | 21,576 | 0 |
| 14 | 158,686 | 10,155,904 | 455,895 | 0 |

For size 14, all 455,895 replay row keys match the independently
generated list in order. There were 416,230 scalar correction
passes, 328,620 rank-six passes, 201,530 pin passes and 73,364
correlation-budget passes. None admitted opposite radical means
with the necessary palette and mod-three spectrum count.

```sh
c++ -O3 -std=c++20 rank-eight-d164-s12-s13-small-corr-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d162-few-flip-short-means-xor.cpp -o /tmp/short
for e in 2 3 4 5 6; do
  /tmp/shapes "$e" 2 > "/tmp/w2-$e.rows"
  /tmp/short "$e" 2 "$((27-e))" < "/tmp/w2-$e.rows"
done
```
