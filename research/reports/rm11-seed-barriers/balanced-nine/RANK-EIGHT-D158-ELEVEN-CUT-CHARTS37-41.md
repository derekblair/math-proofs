# Exact external exclusions for charts 37 and 41

All eight left-XOR residues completed and passed independent
provenance and sealed replay audits in each scope.

| Chart | Corrections | Walsh weight | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 37 | 11 | 91 | 217,072,963,513 | 0 | 0 |
| 41 | 10 | 88 | 23,967,965,186 | 92 | 0 |
| 41 | 12 | 88 | 26,128,360,983 | 0 | 0 |

This makes 56 of 167 exact external exclusions in the affine-rank-eight,
31-point, minimum-eleven branch. None of these new exclusions is
Lean-certified. The original problem remains open.

For each row:
```sh
bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-phase-table
python3 audit-shards.py CHART CORRECTIONS 8 m31-phase-table
```
