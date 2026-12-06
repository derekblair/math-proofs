# Chart 27 replay at ten and twelve corrections

For Walsh weight 94, all eight left-XOR residues finished in both
budgets. Each input and executable hash and all sealed replay blocks
passed the independent audit.

| Corrections | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|
| 10 | 83,121,819,251 | 0 | 0 |
| 12 | 150,066,853,524 | 0 | 0 |

Neither budget reached a mean test. Across the rank-eight,
31-point, minimum-eleven branch this brings exact external coverage to
36 of 167 chart/budget pairs excluded. This does not certify the
exclusions in Lean or resolve the published nonlinearity problem.

```sh
bash run-sharded-durable.sh 27 10 94 8 m31-phase-table
bash run-sharded-durable.sh 27 12 94 8 m31-phase-table
python3 audit-shards.py 27 10 8 m31-phase-table
python3 audit-shards.py 27 12 8 m31-phase-table
```
