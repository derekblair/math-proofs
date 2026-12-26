# The six-dimensional unsigned witness cannot meet the ten-correction count

The [specific 33-point support](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SIX-POLAR-ZERO-WITNESS.md)
that realizes the six-dimensional zero-digit geometry has no permitted
signing in the weight-136, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
This does not exclude other supports in the same geometry.

For a sign function epsilon on this support S, write
`W_e(y)=sum_(x in S) epsilon(x)(-1)^(x dot y)`.
The centered ternary coordinate is zero precisely when this integer
vanishes modulo three, as in the
[signed-coset reduction](RANK-EIGHT-D156-D158-NINETEEN-POINT-COSET-PROFILES.md).
At this endpoint m+w=43, so m=33 requires exactly ten such coordinates.

Multiplying the signs by any affine character only permutes the 256
Walsh values and may negate them. The support has affine rank eight.
Choose nine of its lifted columns (x,1) forming a basis.
Each choice of signs is equivalent under a unique affine character
to one with positive signs on those nine columns. Thus there are
exactly 2^24 normalized signings to check.

The [primary exact replay](rank-six-polar-zero-signed-cosets.cpp) uses
a reflected binary Gray order, so each step changes one sign. Its
256 residues are updated by plus or minus twice the affected character
in the field of three elements. It also checks 1,025 sampled states
against direct integer sums. An [independent portable replay](rank-six-polar-zero-signed-cosets-replay.cpp)
chooses the normalization basis from the opposite point order and
stores the ternary residues in two bitplanes. Both produce the same
[full histogram](rank-six-polar-zero-signed-cosets.log).

The minimum number of zeros modulo three is **43**, attained in
64 normalized signings. There are zero with ten. This sign census
is externally verified by exact replay, not Lean. Only the unsigned
existence certificate is Lean-checked.

Portable replay:

```sh
c++ -std=c++20 -O3 rank-six-polar-zero-signed-cosets-replay.cpp -o /tmp/rank-six-signs
/tmp/rank-six-signs | diff - rank-six-polar-zero-signed-cosets.log
```
