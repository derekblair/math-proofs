# Chart 68 excluded at ten and twelve corrections

For Walsh weight 76, all eight right-three-plane residues completed
for both correction counts, with no survivors.

| Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- |
| 10 | 22,340,768,342 | 0 | 0 |
| 12 | 6,346,411,435 | 449 | 0 |

All 16 provenance and sealed-block audits passed. Independent quota
counts reproduced all 449 test calls from 449 pins, matching each
terminal record. This checks counts, not mean predicate correctness.

Replay:

```sh
bash run-sharded-durable.sh 68 10 76 8 m31-right-three-planes
bash run-sharded-durable.sh 68 12 76 8 m31-right-three-planes
```

These are two more exact external exclusions in the scoped branch
(99 of 167 in the attached ledger), not Lean certificates. The
balanced nine-variable nonlinearity problem remains open.
