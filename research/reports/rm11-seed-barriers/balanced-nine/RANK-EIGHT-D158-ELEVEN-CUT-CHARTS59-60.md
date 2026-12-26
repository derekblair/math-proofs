# Three more exact exclusions, in charts 59 and 60

All eight right-three-plane residues completed for each entry.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 59 | 76 | 10 | 25,968,786,875 | 0 | 0 |
| 59 | 76 | 12 | 9,719,456,759 | 212 | 0 |
| 60 | 67 | 11 | 11,340,944,352 | 2,352 | 0 |

All 24 seals and mean-block concatenations passed the provenance
checks. Independent math checks reconstructed the 2,564 physical mean
calls from the 2,248 emitted pins. The counts matched exactly per
residue. This does not independently replay the mean predicates.

Replay from the continuation workspace:

```sh
bash run-sharded-durable.sh 59 10 76 8 m31-right-three-planes
bash run-sharded-durable.sh 59 12 76 8 m31-right-three-planes
bash run-sharded-durable.sh 60 11 67 8 m31-right-three-planes
```

This makes 86 of 167 fully excluded chart/count pairs in the scoped
branch. These are external exact computations, not Lean certificates.
The original balanced nonlinearity problem remains open.
