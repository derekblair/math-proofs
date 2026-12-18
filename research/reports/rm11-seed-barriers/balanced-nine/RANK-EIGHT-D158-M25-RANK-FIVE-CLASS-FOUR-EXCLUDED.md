# Rank-five signed class 4 is excluded at 25 points

This excludes the entire signed short-side class in the
25-point, rank-eight, weight-136, distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
Thirteen of eighteen classes in this branch are now excluded.
Five classes, the 25-point branch and the full problem remain
open. This is exact external enumeration, not a Lean certificate.

The projected coverage permits local correction counts 12,
14, 16 and 18. The [paired capacity
pass](RANK-EIGHT-D158-M25-PAIRED-CAPACITY-CLASS-TWO-EXCLUDED.md)
excludes the count-12 slots; the [previous rank-five
replay](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-EXCLUDED.md)
excludes count 14. The final two counts have 233 and 74
radical slots. Both lists are exhausted here:

| Check | 16 corrections | 18 corrections |
|---|---:|---:|
| Exact projected joins | 2,152,126 | 1,146,248 |
| After omitted zero-pair completion | 96,830 | 126,238 |
| Physical lifts after affine normalization | 669,544,064 | 970,829,632 |
| Scalar palette | 1,533,018 | 1,836,252 |
| Quadratic phase rank six | 1,075,038 | 1,130,184 |
| Signed local pins | 150,468 | 164,160 |
| Exact opposite quota calls | 175,344 | 164,160 |
| Survivors | 0 | 0 |

Because the centered chart depends on the lower five
coordinates, its transform vanishes on three of the four
upper-coordinate cosets. The physical solver fixes the
low-coset phase from each projected seed, then performs
a 32-point Walsh transform for each of the other three
cosets. On the count-14 regression this split lift agrees
byte for byte with the original 128-point lift.

Each seed bank is divided into 16 interleaved shards.
An independent checker verifies exact seed and lift coverage,
counts all feasible opposite quotas, and evaluates 256
signed Walsh controls at each count. The plain and optimized
opposite checkers agree in every shard. No pin orbit quotient
is used.

Concatenate [part 0](m25-r5-j4-final-part-00) and
[part 1](m25-r5-j4-final-part-01), then base64-decode.
The gzip SHA-256 is
`d11a1dd2be9e2cec794a397343b3c36637a8a26f69f7dfdb44162f4ae4464900`.
Use `bash replay-r5-j4.sh 16` or `bash replay-r5-j4.sh 18`
after extraction. The preceding reports and archives supply
the upstream chart, symmetry and moment reductions.
