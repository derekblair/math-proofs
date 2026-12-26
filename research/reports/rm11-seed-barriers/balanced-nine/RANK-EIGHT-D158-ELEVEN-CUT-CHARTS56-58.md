# Exact exclusions in charts 56 through 58

All eight residues of each listed right-three-plane partition completed.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 56 | 85 | 11 | 66,801,382,355 | 33,724 | 0 |
| 57 | 82 | 10 | 502,366,965 | 0 | 0 |
| 57 | 82 | 12 | 2,642,938,690 | 0 | 0 |
| 58 | 94 | 10 | 61,574,413,200 | 0 | 0 |
| 58 | 94 | 12 | 130,206,692,438 | 0 | 0 |

Each listed residue passed the provenance and sealed-block audits.
For new residues not in the preceding quota audit, a separate check
recomputed the physical mean-test counts from the retained pins.
It also checked the five newly completed chart 49 k11 residues
18 through 22; those do not yet close that chart.

Reproduce from the continuation workspace:

```sh
bash run-sharded-durable.sh 56 11 85 8 m31-right-three-planes
bash run-sharded-durable.sh 57 10 82 8 m31-right-three-planes
bash run-sharded-durable.sh 57 12 82 8 m31-right-three-planes
bash run-sharded-durable.sh 58 10 94 8 m31-right-three-planes
bash run-sharded-durable.sh 58 12 94 8 m31-right-three-planes
```

The branch has at least 83 of 167 fully excluded chart/count pairs.
These are external exact computations, not Lean certificates or a
solution to the original balanced Boolean nonlinearity problem.
