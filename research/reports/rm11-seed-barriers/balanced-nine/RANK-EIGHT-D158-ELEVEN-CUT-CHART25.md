# Exact exclusions for chart 25

All eight left-XOR residues of the phase-table enumerator completed
for each chart 25 budget. Independent provenance and sealed block
checks reproduced terminal counts.

| Corrections | Walsh weight | Ordered budget pairs | Mean tests | Live |
|---:|---:|---:|---:|---:|
| 10 | 88 | 123,025,026,846 | 0 | 0 |
| 12 | 88 | 103,979,299,755 | 0 | 0 |

Neither budget reached the mean test. These exclusions account for
33 of 167 total completed chart/budget pairs in the affine-rank-eight,
31-point, minimum-eleven branch. This is exact external computation,
not Lean certification; the original Boolean nonlinearity problem
and the overall branch remain open.

```sh
bash run-sharded-durable.sh 25 10 88 8 m31-phase-table
bash run-sharded-durable.sh 25 12 88 8 m31-phase-table
python3 audit-shards.py 25 10 8 m31-phase-table
python3 audit-shards.py 25 12 8 m31-phase-table
```
