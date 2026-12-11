# Three more exact exclusions: charts 54 and 55

The affine-rank-eight minimum-eleven search completed three additional
eight-residue right-three-plane partitions:

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 54 | 79 | 11 | 33,964,472,101 | 1,029,921 | 0 |
| 55 | 88 | 10 | 136,199,476,089 | 1,327 | 0 |
| 55 | 88 | 12 | 138,021,147,424 | 239 | 0 |

All 24 residues passed the provenance and independent sealed-block
checks. Physical mean tests may include repeated orbit representatives.
The experimental signed-pivot gate was not enabled. The chart and
correction-count pairs are disjoint ledger entries.

Replay from the continuation workspace:

```sh
bash run-sharded-durable.sh 54 11 79 8 m31-right-three-planes
bash run-sharded-durable.sh 55 10 88 8 m31-right-three-planes
bash run-sharded-durable.sh 55 12 88 8 m31-right-three-planes
```

These three entries bring the audited minimum-eleven coverage to at
least 78 of 167. Partial shard sets do not count as exclusions. These
are external exact computations, not Lean certificates. The published
balanced nine-variable nonlinearity problem remains open.
