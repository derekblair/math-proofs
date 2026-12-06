# Chart 69 exact exclusion and a negative fourth-moment control

Chart 69, Walsh weight 67 and 11 corrections, completed all eight
right-three-plane residues. There were 9,600,289,749 nominal ordered
pairs, 118,541 physical mean calls and zero survivors. All eight
provenance and sealed-block audits passed. An independent quota
recount matched all calls from the 110,348 emitted pins. This brings
the branch to at least 100 of 167 external exact exclusions.
It is not a Lean certificate or a solution to the full problem.

Replay: `bash run-sharded-durable.sh 69 11 67 8 m31-right-three-planes`.

## Fourth-moment control

For the signed correction support of size k, let T be its Walsh
transform. By expanding the fourth power and summing characters,
128^{-1} sum_y T(y)^4 is k + 6 binom(k,2) plus 24 times the signed
sum over distinct unordered four-point sets with XOR zero. The
pair terms do not depend on signs. Parseval therefore gives

```text
sum_y (T(y)^4 - (3k - 2) T(y)^2) = 0 mod (128 * 24).
```

The attached bitset dynamic program imposes this congruence and
exact Parseval simultaneously on the permitted scalar values in
each chart. It relaxes other cross-coordinate restrictions. All
167 chart/count pairs pass this relaxation: it provides no new
exclusions and is not enabled in the production search.
