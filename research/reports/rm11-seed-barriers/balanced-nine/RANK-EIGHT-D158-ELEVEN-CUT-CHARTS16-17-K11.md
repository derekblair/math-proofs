# Two further eleven-correction scopes excluded

Each row below is one complete eight-residue partition of the exact
numeric-order search, with checksum-verified inputs and sealed blocks.

| Chart | Corrections | Weight | Ordered budget pairs | Mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 16 | 11 | 91 | 124,487,056,996 | 0 | 0 |
| 17 | 11 | 85 | 252,836,870,935 | 12,047 | 0 |

Chart 16 has no scalar palette survivor. The physical mean test count
for chart 17 may repeat orbits across residues or different budgets.
All 16 block audits passed. There are now 21 of 167 signed
chart/correction scopes excluded in the rank-eight, 31-point,
minimum-eleven branch, not a full result or a Lean-certified exclusion.

```sh
bash run-sharded-durable.sh 16 11 91 8
bash run-sharded-durable.sh 17 11 85 8
python3 audit-shards.py 16 11 8 m31-orbit-mask
python3 audit-shards.py 17 11 8 m31-orbit-mask
python3 audit-coverage.py
```
