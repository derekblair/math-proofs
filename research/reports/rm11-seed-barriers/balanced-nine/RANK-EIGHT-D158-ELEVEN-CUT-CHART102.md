# Exact exclusions in chart 102

Both rows use complete eight-residue right-three-plane partitions.

| Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- |
| 88 | 10 | 204,737,810,040 | 775 | 0 |
| 88 | 12 | 233,151,523,304 | 0 | 0 |

All 16 residues passed provenance and block checks. An independent
quota audit recovered the 775 physical mean calls from 775 emitted
pins. No pins reached mean replay at 12 corrections: that exclusion
depends on the preceding necessary gates, not on an empty replay.
Ordered pair counts describe candidates before filtering.

Replay with `bash run-sharded-durable.sh 102 K 88 8 m31-right-three-planes`
for K = 10 and 12. The ledger closes 156 of 167 cases (54/58,
47/49, and 55/60 at 10, 11, and 12 corrections). This is exact external
computation for one rank-eight, 31-point branch at ambient weight 136,
half-distance 158, and minimum 11, not a Lean certificate.
The larger conjecture remains open.
