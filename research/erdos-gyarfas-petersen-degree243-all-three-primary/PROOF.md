# Complete degree 243 for Petersen covers with 3-group monodromy

**Theorem (exact computer-assisted).** Every connected 243-sheet Petersen graph cover whose monodromy group is a 3-group contains a simple cycle of power-of-two length. This includes nonregular covers. It does not cover other monodromy groups, higher cover degrees, or the unrestricted Erdős–Gyárfás conjecture.

Use the [degree-81 stabilization and voltage normalization](../erdos-gyarfas-petersen-degree81-all-three-primary/PROOF.md): refine the stabilizer index in the finite 3-group into normal index-three steps. There are now five cyclic three-cover factors. The first factor is one of 13 normalized cyclic Petersen covers. We work after two factors, in a graph of order 90 with three steps remaining.

## Coverage by first-stage family

| First-stage representatives | Exact packet |
| --- | --- |
| 9, 12 | [Literal equal-connector orbit replay](../erdos-gyarfas-petersen-degree243-family9/PROOF.md) |
| 2, 6, 7 | [Cylinders and rank-29 connector implication](../erdos-gyarfas-petersen-degree243-families-2-6-7/PROOF.md) |
| 0, 5, 10, 11 | [Cylinders and Petersen-minus-edge motif](../erdos-gyarfas-petersen-degree243-families-0-5-10-11/PROOF.md) |
| 1, 8 | [Cylinders and both kinds of scale-eight odd-split twists](../erdos-gyarfas-petersen-degree243-families-1-8/PROOF.md) |
| 3, 4 | This packet |

For representative 3, 3,823 equal-connector cylinders cover all nonzero second-stage voltages except the signed orbit of code 1,633,689. For representative 4, 3,901 such charts cover all except the signed orbit of code 14,881,077. The cylinder replay validates literal equal connectors and adjacency, recomputes all sheet-offset conditions, and checks the full 16-dimensional ternary domain, excluding only codes reached from the stated holdout by checked graph symmetries and sign. Equal-connector charts use the previously verified three-lift atlas. 

## Two literal weighted cores

Each of the two exceptional 90-vertex graphs contains a literal subdivision of a six-vertex, nine-edge weighted core. The paths expand the cores to 23 and 21 vertices respectively. The local two-lift proofs of these cores were part of the [earlier 81-sheet result](../erdos-gyarfas-petersen-degree81-rank4-holdouts/PROOF.md); this packet proves the **three**-lift statement for both cores. The lifts of a subdivision correspond to lifts of the weighted graph because a path's transported sheet is the composition of its edge transports.

For the first of these local three lifts, a zero local voltage gives disjoint isomorphic copies and uses the prior two-lift check. For each core there are 40 other first voltages up to sign, since the rank is four. Most first graphs contain either a literal doubled square or a literal subdivision of one of the certified weighted compact templates. Those templates come with exact two-lift checks against all remaining local voltages, not sample checks. Every weighted subdivision is validated against the rebuilt ordinary graph.

There is one remaining local state in the 21-vertex core. It gives a 63-vertex graph of rank ten. Here three actual rank-four subcharts each have a small set of excluded next voltages for their separate two-lift proofs. The replay mathematically projects the 63-vertex graph's next normalized voltage onto each chart and checks every signed ambient assignment. At most nine ambient assignments can fall into all three exclusions. For each of these nine exact assignments, rebuild the 189-vertex graph and suppress its degree-two paths with exact weights. In its 54-vertex weighted core, the checker validates a list of literal simple dyadic circuits. The union of their zero-return equations covers every final voltage: take a basis of their span, suppose every circuit voltage is nonzero, and verify that no assignment of 1 or 2 to the basis values can avoid all the listed zeros. The nine graphs are handled by 416 concrete final circuits in total. A simple weighted circuit lifts without changing length when its return voltage is zero, and expansion preserves simplicity because weighted paths are internally disjoint.

## Replay

Run `bash replay.sh` to check the literal exceptional embeddings, the local three-lift proofs, and the two exact cylinder unions. Expected final cylinder lines are `3 3823 0` and `4 3901 0`. The zero counts all unaccounted second-stage codes, after the two independently verified exceptional orbits have been removed. Numbered parts are joined to reconstruct one compressed core-data file; they are not trusted checker outputs. The other packets in the table supply the remaining first-stage cases.

This is an exact computer-assisted theorem with independent geometry and voltage checks, not an end-to-end Lean proof. The separate Lean results on the branch should be read with their stated scope.
