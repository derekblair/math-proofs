# Exact exclusions in charts 12 and 100

All three rows completed homogeneous right-three-plane partitions.

| Chart | Walsh weight | Corrections | Residues | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- | --- |
| 12 | 88 | 10 | 32 | 875,863,452,676 | 18,823 | 0 |
| 100 | 88 | 10 | 8 | 85,795,409,706 | 2,229 | 0 |
| 100 | 88 | 12 | 8 | 75,499,671,335 | 178 | 0 |

All 48 residues passed provenance and block checks. The separate
quota audit reconstructed all 21,230 physical mean calls from
19,219 emitted pins. The physical counts may include repeated
orbits. The pair counts describe the search before filtering.

Replay each row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT RESIDUES m31-right-three-planes`.
The cumulative ledger now closes 153 of 167 chart/correction rows
(53/58 at 10 corrections, 46/49 at 11, and 54/60 at 12).
These are exact external computations for the rank-eight, 31-point
branch at ambient weight 136, half-distance 158, and minimum 11.
They are not Lean certificates, and the conjecture remains open.
