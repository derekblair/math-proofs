# Five further exact exclusions in charts 6 and 90 through 92

Every row completed a homogeneous right-three-plane partition.

| Chart | Walsh weight | Corrections | Residues | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- | --- |
| 6 | 88 | 10 | 32 | 191,869,324,509 | 1,684 | 0 |
| 90 | 88 | 12 | 8 | 285,303,562,653 | 0 | 0 |
| 91 | 70 | 10 | 8 | 6,518,226,773 | 83,004 | 0 |
| 91 | 70 | 12 | 8 | 1,304,296,622 | 22,644 | 0 |
| 92 | 97 | 11 | 8 | 2,752,329,265 | 0 | 0 |

All 64 seals and mean-block concatenation audits passed. A separate
recount derived 107,332 calls from 88,643 emitted pins and matched
every residue's recorded call count. The experimental full-support
gate was not enabled.

Replay with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT RESIDUES m31-right-three-planes`.
The ledger reaches 137 of 167 exact external exclusions in one
branch. They are not Lean certificates; the full conjecture remains open.
