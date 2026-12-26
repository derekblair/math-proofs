# Four new exact exclusions in charts 88 through 90

Each result is from a complete eight-residue right-three-plane
partition, with zero surviving mean tests.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests |
| --- | --- | --- | --- | --- |
| 88 | 91 | 11 | 466,874,055,071 | 0 |
| 89 | 82 | 10 | 79,237,801,981 | 114,944 |
| 89 | 82 | 12 | 43,942,442,263 | 69,860 |
| 90 | 88 | 10 | 335,507,520,454 | 333 |

All 32 provenance and sealed-block audits passed. Independent quota
counts recovered 185,137 physical mean calls from 177,814 emitted
pins. Chart 21 k10 orbit-mask residues 29 and 30 also passed separate
block audits. Chart 21 was already excluded by the complete phase-table
partition and is not counted again.

Replay each new row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.
The ledger reaches 132 of 167 exact external exclusions in one branch.
These are not Lean certificates or a solution to the full balanced
nine-variable nonlinearity problem.

Chart 21's final orbit-mask residue also completed. All 32 terminal
records now match the earlier phase-table partition byte-for-byte:
960,279,458,280 nominal ordered pairs, 15,899,966 physical calls, and
zero survivors in each run. The final seal and block records passed
audit. This is a repeat check of an existing exclusion, not a new
one. Replay the comparison with `python3 compare-chart21-terminal.py`.
