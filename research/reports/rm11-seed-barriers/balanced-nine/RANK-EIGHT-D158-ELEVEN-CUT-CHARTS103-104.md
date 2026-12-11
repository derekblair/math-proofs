# Exact exclusions in charts 103 and 104

All three rows use complete eight-residue right-three-plane partitions.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 103 | 76 | 12 | 18,221,923,753 | 892,852 | 0 |
| 104 | 94 | 10 | 170,879,919,035 | 0 | 0 |
| 104 | 94 | 12 | 250,454,549,652 | 0 | 0 |

All 24 residues passed provenance and block checks. A separate quota
audit recovered 892,852 physical mean calls from 892,852 emitted pins.
Chart 104 emitted no pins after its preceding necessary gates.
Nominal pair counts are before filtering, not calls to the mean solver.

Replay each row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.
The audited exact ledger now closes 160 of 167 rows (56/58, 47/49,
57/60 at 10, 11, and 12 corrections). This is external computation
for one rank-eight, 31-point branch with ambient weight 136,
half-distance 158, and minimum 11, not a Lean certificate.
The full branch and conjecture remain open.
