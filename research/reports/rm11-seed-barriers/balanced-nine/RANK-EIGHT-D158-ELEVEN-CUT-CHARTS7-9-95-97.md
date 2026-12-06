# Exact exclusions in charts 7, 9 and 95 through 97

Every listed row is a homogeneous right-three-plane partition with
no surviving mean test.

| Chart | Walsh weight | Corrections | Residues | Nominal ordered pairs | Physical mean tests |
| --- | --- | --- | --- | --- | --- |
| 7 | 82 | 10 | 32 | 179,635,607,275 | 842,279 |
| 9 | 88 | 10 | 32 | 30,227,611,154 | 399 |
| 95 | 76 | 10 | 8 | 43,269,092,656 | 0 |
| 95 | 76 | 12 | 8 | 15,566,069,865 | 6,906 |
| 96 | 88 | 10 | 8 | 38,961,220,386 | 24 |
| 96 | 88 | 12 | 8 | 38,379,775,430 | 0 |
| 97 | 79 | 11 | 8 | 88,498,825,494 | 30,525 |

All recorded provenance, block and quota-count audits passed.
The experimental full-support gate was not used.

Replay each listed row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT RESIDUES m31-right-three-planes`.
These are exact external computations for one branch, not Lean
certificates or a solution to the full conjecture.

The independent quota audit reconstructed 880,133 physical mean calls
from 798,399 emitted pins across the 104 completed residues in this
checkpoint. The new ledger has 147 of 167 external exact exclusions.
