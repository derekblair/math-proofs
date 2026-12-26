# Ten new exact exclusions across charts 70 through 75

Every row is a complete eight-residue right-three-plane partition.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 70 | 100 | 10 | 118,586,311,942 | 0 | 0 |
| 70 | 100 | 12 | 296,768,464,193 | 0 | 0 |
| 71 | 76 | 10 | 4,486,930,749 | 0 | 0 |
| 71 | 76 | 12 | 3,614,002,571 | 1,211 | 0 |
| 72 | 94 | 12 | 1,221,331,677 | 0 | 0 |
| 73 | 91 | 11 | 26,181,183,972 | 0 | 0 |
| 74 | 82 | 10 | 21,914,120,308 | 0 | 0 |
| 74 | 82 | 12 | 27,124,681,707 | 0 | 0 |
| 75 | 100 | 10 | 917,510,850 | 0 | 0 |
| 75 | 100 | 12 | 24,064,687,625 | 0 | 0 |

All 80 provenance and sealed-block audits passed. The independent
quota checker reconstructed all 1,211 physical mean calls from
1,211 emitted pins. Three additional chart 21 k10 orbit-mask residues
passed their separate block audits; they do not close chart 21.

Reproduce each row using
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.
The ledger now records at least 110 of 167 exact external exclusions
in the scoped branch. No end-to-end Lean certificate or solution to
the full balanced nonlinearity problem is claimed.
