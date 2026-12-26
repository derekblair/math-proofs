# Charts 30 and 31 excluded at both remaining budgets

All eight left-XOR residues were completed and their provenance and
sealed replay independently audited for each reported budget.

| Chart | Corrections | Walsh weight | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 30 | 10 | 82 | 31,471,115,218 | 2,759 | 0 |
| 30 | 12 | 82 | 35,697,722,309 | 8,122 | 0 |
| 31 | 10 | 76 | 24,031,696,799 | 175,092 | 0 |
| 31 | 12 | 76 | 8,681,535,548 | 140,393 | 0 |

These are counts from the exact external replay, not Lean certificates.
Physical tests may count repeated orbits. The rank-eight,
31-point, minimum-eleven branch is now 43 of 167 completed
chart/budget exclusions; the published problem remains open.

```sh
for k in 10 12; do
  bash run-sharded-durable.sh 30 "$k" 82 8 m31-phase-table
  bash run-sharded-durable.sh 31 "$k" 76 8 m31-phase-table
  python3 audit-shards.py 30 "$k" 8 m31-phase-table
  python3 audit-shards.py 31 "$k" 8 m31-phase-table
done
```
