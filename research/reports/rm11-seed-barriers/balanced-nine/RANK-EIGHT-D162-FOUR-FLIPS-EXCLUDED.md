# Four flips are impossible at rank-eight half-distance 162

This excludes the four-flip branch in both remaining profiles for
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It is a written reduction with exact finite checks, not a Lean proof.

The [affine moments and pair count](RANK-EIGHT-D162-FEW-FLIPS-FORCED-UNPAIRED.md)
force an unpaired direction of smaller side at most 13. With
at most four correction terms the two sides have full affine rank,
so neither has fewer than eight sites. A full-rank size-eight side
needs at least seven corrections by the
[local basis calculation](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md).
For size nine the affine basis and one extra site force an absolute
Walsh peak of at least 36 by the
[zero-flip local calculation](RANK-EIGHT-D166-ZERO-FLIP-EXCLUSION.md).
But |A| is at most 18+3k, which is at most 30 with k<=4 corrections.
The remaining smaller sizes are therefore 10, 11, 12 and 13.

The [affine normalizer and correlation method](RANK-EIGHT-D162-ZERO-FLIPS-EXCLUDED.md)
extend to up to four unpaired corrections. In the small row the
correction sign equals the centered inverse sign. Splitting the
integer equation A−3T modulo four gives a constant residue of two,
so the XOR of correction sites equals the XOR of nonzero centered
sites. The cut search uses this to fix the final correction location
or enumerate every feasible final pair, after imposing the exact
integer palette. It tests rank six and the sign pins. For each
correlation-budget survivor, it checks the complementary radical
means with exact correction counts and sign-loss budget, relaxed
only by the allowed mod-three spectrum count per pair.
No candidate survives even that relaxation.

| Smaller side | Unsigned support forms | Signed rows | Scalar-prefilter rows | Opposite mean passes |
|--:|--:|--:|--:|--:|
| 10 | 17 | 68 | 39 | 0 |
| 11 | 104 | 832 | 294 | 0 |
| 12 | 1,131 | 18,096 | 8,372 | 0 |
| 13 | 13,201 | 422,432 | 174,270 | 0 |

Replay (the opposite support size is 33−(8+e)):

```sh
c++ -O3 -std=c++20 rank-eight-d164-s12-s13-small-corr-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d162-few-flip-short-means-xor.cpp -o /tmp/short
for e in 2 3 4 5; do
  /tmp/shapes "$e" 4 > "/tmp/w4-$e.rows"
  /tmp/short "$e" 4 "$((25-e))" < "/tmp/w4-$e.rows"
done
```
