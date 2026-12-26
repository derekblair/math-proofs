# Four new exact exclusions across charts 84 through 86

All eight right-three-plane residues completed for each entry.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 84 | 88 | 12 | 202,712,350,347 | 1,908 | 0 |
| 85 | 94 | 10 | 44,182,136,264 | 0 | 0 |
| 85 | 94 | 12 | 79,698,629,564 | 0 | 0 |
| 86 | 85 | 11 | 64,647,128,746 | 0 | 0 |

All 32 provenance and sealed-block checks passed. The independent
quota check counted 1,908 physical calls from 1,908 pins, matching
the terminal records per residue. Chart 21 k10 residues 23 through 25
also passed their separate audits, but do not complete that chart.

Replay each table row via
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.
The ledger now records 127 of 167 exact external exclusions in this
branch. These are not Lean certificates and do not settle the
original balanced nine-variable nonlinearity problem.

Status recheck: [Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
asks about balanced functions. The [recent structural report](https://isitsolved.com/journal/2611.00013/structural-obstructions-and-radical-coset-constraints-for)
does not give a balanced witness or eliminate this rank-eight weight-136
profile. The known unrestricted maximum of 242 answers a different
question. This check is not a claim of priority.
