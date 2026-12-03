# Degree-243 Petersen first-stage representatives 1 and 8

**Theorem (exact computer-assisted).** Every connected 243-sheet Petersen cover with 3-group monodromy that factors through first-stage representative 1 or 8 contains a simple dyadic cycle. These are the normalized cyclic three-cover representatives in the [earlier list](../erdos-gyarfas-petersen-nine-sheet-three-primary/PROOF.md), including base relabelings. The two additions bring the verified degree-243 roster to eleven of thirteen first-stage families.

Refine the stabilizer index into five cyclic three-cover steps as in the [degree-81 proof](../erdos-gyarfas-petersen-degree81-all-three-primary/PROOF.md). After the first-stage factor, the normalized second-stage space is the set of 43,046,720 nonzero ternary 16-tuples.

- For representative 1, 3,695 literal equal-connector doubled-square charts cover all second-stage voltages except the signed orbits represented by the codes 531,441 and 5,845,851.
- For representative 8, 5,167 such charts cover all voltages except the signed orbit represented by code 61,236.

The checker reconstructs and validates the literal charts, signed automorphism orbit maps, and union of the exact projected voltage masks. Equal connectors are closed by the [three-lift atlas](../erdos-gyarfas-petersen-degree81-ten-families/PROOF.md), with uniform dyadic rescaling where required.

For the three exceptional graphs, literally reconstruct the 90-vertex graphs and check an embedded scale-eight doubled square with split 3/13, including opposite attachments, adjacency and disjointness. The [non-pure scale-eight atlas](../erdos-gyarfas-scale8-split3-three-lifts/PROOF.md) handles every local first voltage except the two pure connector twists. The [pure connector theorem](../erdos-gyarfas-doubled-square-pure-connector-three-lifts/PROOF.md) handles those remaining assignments. Thus any three remaining cyclic covers of each exceptional graph also contain a dyadic cycle.

Run `bash replay.sh` for the literal graph and packed voltage checks. The expected cylinder lines are `1 3695 0` and `8 5167 0`, with the verified exceptional orbit codes allowed. This is not a Lean proof. At degree 243, representatives 3 and 4 are not settled here.
