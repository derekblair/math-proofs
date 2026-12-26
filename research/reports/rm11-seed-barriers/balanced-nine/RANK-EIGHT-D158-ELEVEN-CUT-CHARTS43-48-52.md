# Five more exact exclusions in the minimum-eleven branch

| Chart | Corrections | Walsh weight | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 43 | 12 | 82 | 345,653,201,077 | 1,742,009 | 0 |
| 48 | 10 | 88 | 255,900,816,073 | 2,877 | 0 |
| 48 | 12 | 88 | 207,064,987,242 | 1,623 | 0 |
| 52 | 10 | 82 | 123,990,862,540 | 20,800 | 0 |
| 52 | 12 | 82 | 74,396,903,015 | 21,210 | 0 |

Every row completed all eight residues. The provenance and sealed
block audits passed independently for all 40. Chart 43 used the
canonical phase table; each chart 48 and 52 partition used only the
three-plane right counts, with the signed-pivot gate off. Physical
tests are not a count of distinct orbits.

These runs put the affine-rank-eight, 31-point, minimum-eleven
branch at 70 of 167 external exact exclusions. Neither these
exclusions nor the published original problem have a Lean
certificate here.

For each row, run the durable wrapper and audit with
m31-phase-table for chart 43 or m31-right-three-planes for the
other two charts:
```sh
bash run-sharded-durable.sh CHART CORRECTIONS WALSH_WEIGHT 8 VARIANT
python3 audit-shards.py CHART CORRECTIONS 8 VARIANT
```
