# Exact exclusions in charts 11 and 98

Both rows use the homogeneous right-three-plane partition.

| Chart | Walsh weight | Corrections | Residues | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- | --- |
| 11 | 82 | 10 | 32 | 177,230,784,384 | 237,660 | 0 |
| 98 | 97 | 11 | 8 | 489,431,282,820 | 0 | 0 |

All 40 residues passed provenance and block checks. The independent
quota audit reconstructed all 237,660 physical mean calls from
219,551 emitted pins. Chart 98 emitted no pins after the preceding
necessary gates, so its empty mean replay alone is not an exclusion
certificate. The pair counts describe the unfiltered search, not the
number of mean calls.

Replay each row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT RESIDUES m31-right-three-planes`.
The cumulative exact ledger closes 149 of 167 chart/correction rows:
51/58 at 10 corrections, 45/49 at 11, and 53/60 at 12. These are
external exact computations for the rank-eight, 31-point branch with
ambient weight 136, half-distance 158, and minimum 11. They are not
Lean certificates, and neither this branch nor the conjecture is closed.
