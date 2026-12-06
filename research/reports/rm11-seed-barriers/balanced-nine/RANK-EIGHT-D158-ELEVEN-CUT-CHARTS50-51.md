# Exact replay excludes chart 50 and both chart 51 budgets

All eight residues for each scope completed with the three-plane
right-count executable, signed-pivot gate off. All 24 provenance and
block comparisons passed independently.

| Chart | Corrections | Walsh weight | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 50 | 11 | 85 | 36,318,217,797 | 63 | 0 |
| 51 | 10 | 94 | 16,235,328,230 | 0 | 0 |
| 51 | 12 | 94 | 68,595,511,156 | 0 | 0 |

These runs bring exact external coverage to 73 of 167 exclusions
in this branch, not Lean certification or a solution of the original
problem. The physical tests are not a distinct-orbit count.

```sh
bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes
python3 audit-shards.py CHART CORRECTIONS 8 m31-right-three-planes
```
