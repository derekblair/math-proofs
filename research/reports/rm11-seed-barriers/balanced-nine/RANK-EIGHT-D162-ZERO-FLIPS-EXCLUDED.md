# Zero flips are impossible at rank-eight half-distance 162

This excludes the zero-flip branch of both remaining rank-eight
profiles in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It is an exact computation with a written reduction, not a Lean proof
or a resolution of the open problem.

With zero flips the scalar relation gives m=37 spectral support
sites in the eight-dimensional quotient. The integer phase transform
is nonzero everywhere, so the ternary row for either side of any
nonconstant affine split has full affine rank seven. The size-eight
and size-nine rows violate the integer palette bound, and the
size-ten through size-twelve palette screens are empty, as in the
[distance-166 zero-flip reduction](RANK-EIGHT-D166-ZERO-FLIP-EXCLUSION.md).
These are local restrictions independent of the global number of
support sites.

For side sizes s=13,14,15 the attached generator fixes an affine
basis at zero and the seven unit vectors, then uses a sign modulation
to fix all eight basis signs and enumerates both signs on each extra
point. Sorting coordinate rows and extra columns and keeping only
local minima under valid basis exchanges retains a representative
of the global minimum in each affine orbit. The necessary integer
Walsh palette is {12,-4,-20,-36} times a sign. The exact second
program reconstructs that sign, tests that its Boolean exponent
is quadratic of rank six, and uses its Walsh sign on the complementary
spectral hyperplane to bound the correlation of the opposite row.
Its support count is 37-s. For every row with enough correlation
budget it enumerates exactly the allowed sign losses; all alternate
phase extensions with the same complementary support translate the
radical-pair list. The signed pair means must belong to
{6,2,-2,-6,-10,-14,-18}, with the requisite number of nonzero
modulo-three entries across all pairs. This is a necessary relaxation,
so zero surviving means excludes the row without reconstructing it.

| s | Normalized supports | Signed rows | Scalar passes | Rank-six passes | Correlation-budget passes | Mean passes |
|--:|--:|--:|--:|--:|--:|--:|
| 13 | 13,201 | 422,432 | 73 | 56 | 0 | 0 |
| 14 | 158,686 | 10,155,904 | 600 | 600 | 504 | 0 |
| 15 | 1,788,661 | 228,948,608 | 4,683 | 1,214 | 460 | 0 |

Thus every nonconstant affine split would have both sides of
size at least 16. For the 37-point indicator E every nontrivial
integer Walsh coefficient would have magnitude at most 5.
Parseval would then give
`256*37 <= 37^2 + 255*5^2`, whereas the sides are 9,472 and
7,744 respectively. No external coding bound is needed.

```sh
c++ -O3 -std=c++20 rank-eight-d164-s12-s13-small-corr-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d162-w0-small-corr-cuts.cpp -o /tmp/w0
for e in 5 6 7; do
  /tmp/shapes "$e" 0 > "/tmp/w0-$e.rows"
  /tmp/w0 "$e" 0 "$((29-e))" < "/tmp/w0-$e.rows"
done
```
