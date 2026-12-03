# Four more complete 243-sheet Petersen cover families

**Exact result.** Every connected 243-sheet Petersen cover with 3-group monodromy whose first-stage cyclic factor is normalized representative **0, 5, 10 or 11** contains a simple dyadic cycle. The result includes nonregular top covers. This adds four families to the verified earlier five, for nine of thirteen total.

As in the [81-sheet reduction](../erdos-gyarfas-petersen-degree81-all-three-primary/PROOF.md), refine the stabilizer index into cyclic three-cover steps. We work in the 90-vertex second-stage graph, with three cyclic lifts left.

| First-stage representative | Literal equal-connector charts | Residual signed orbits |
| --- | ---: | ---: |
| 0 | 6,539 | 58 |
| 5 | 3,185 | 0 |
| 10 | 3,330 | 0 |
| 11 | 3,683 | 0 |

The cylinders are checked as literal doubled squares with equal connectors at scale 4 or 8. Their projected chart-tree voltage equations and noncollision inequalities cover all 43,046,720 nonzero second-stage voltages for each first-stage representative, except the stated signed residual orbits. The packed replay is the exact bitset checker used in [the earlier 243-sheet packet](../erdos-gyarfas-petersen-degree243-families-2-6-7/PROOF.md). A missing code is excluded from that check only if it has an actual adjacency-verified first-graph automorphism and optional sign change carrying it to a listed residual representative. Equal-connector charts are handled by the earlier three-lift atlas, rescaled uniformly when needed.

Independently reconstruct the actual graph for each of the 58 residual representatives in family 0 and validate the supplied injective embedding of the Petersen graph minus edge (7,9). Apply [the three-lift proof for this motif](../erdos-gyarfas-petersen-minus-edge-three-lifts/PROOF.md). This alternative holds for every local voltage, whether or not any standard equal-connector chart exists in that graph.

Run `bash replay.sh` to check the local motif proof, all 58 literal embeddings, and the four exact cylinder covers. Expected final lines are `0 6539 0`, `5 3185 0`, `10 3330 0`, and `11 3683 0`. The final zero denotes the number of unaccounted second-stage codes after the listed mathematical exceptions are routed to the separate motif proof. This is not an end-to-end Lean proof and does not address representatives 1, 3, 4 or 8 at degree 243.
