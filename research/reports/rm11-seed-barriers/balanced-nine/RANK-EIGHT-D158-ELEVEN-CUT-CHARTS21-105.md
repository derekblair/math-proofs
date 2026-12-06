# Exact exclusions in chart 21 at 12 corrections and chart 105

Both rows use complete homogeneous right-three-plane partitions.

| Chart | Walsh weight | Corrections | Residues | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- | --- |
| 21 | 82 | 12 | 32 | 454,442,941,842 | 5,563,689 | 0 |
| 105 | 85 | 11 | 8 | 596,521,865,418 | 9,294 | 0 |

All 40 residues passed provenance and block checks. Independent quota
checks recovered 5,563,689 and 9,294 physical mean calls from
5,563,689 and 9,144 pins, respectively. Nominal pair counts are before
filtering. The chart 21 run at 10 corrections was already counted in
the ledger and is not a duplicate of the new 12-correction result.

Replay each row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT RESIDUES m31-right-three-planes`.
The ledger closes 162 of 167 rows (56/58, 48/49, and 58/60 at
10, 11 and 12 corrections). The separate manifest reader verifies
each listed representative's weight and 11 exceptional Walsh positions,
selects a single complete partition per case, and hashes its selected
terminal records. It is a bookkeeping check, not an independent
enumeration or proof of the search reduction.

The results are exact external computations in one rank-eight,
31-point branch with ambient weight 136, half-distance 158 and minimum 11.
Neither this branch nor the full conjecture has been certified in Lean.
