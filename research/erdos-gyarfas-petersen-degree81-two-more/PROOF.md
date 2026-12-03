# Two more first-stage families of degree-81 three-primary Petersen covers

**Theorem.** Every connected 81-sheet Petersen cover with 3-group monodromy that factors through a cyclic three-cover of normalized voltage `(0,0,1,0,1,2)` or `(0,1,1,2,1,1)` contains a simple cycle of power-of-two length. These are representatives 5 and 10 in the [13-class list](../erdos-gyarfas-petersen-nine-sheet-three-primary/PROOF.md). The first stage need only be isomorphic over the Petersen graph up to a relabeling of the base.

By the subgroup-chain factorization, the intervening degree-27 and degree-9 stages may be chosen so that each step is a cyclic three-cover. To see this with a prescribed first stage, act with the 3-group of the top covering on its sheet fiber. A first-stage factor corresponds to an intermediate subgroup of index three containing a point stabilizer. Refine the remaining interval by successively taking maximal proper subgroups containing the stabilizer. Each step is normal of index three by the maximal-subgroup theorem for finite 3-groups.

For either first-stage graph, normalize the second-stage voltages on a fixed spanning tree. This leaves 16 freely chosen ternary voltages. We check two exhaustive cases for these voltages.

1. **Covered by a local chart.** Check the stated doubled squares in the 30-vertex first-stage graph. A degree-nine graph contains a doubled square if one first-stage square's three local coordinates vanish, or if its connectors are equal and its local voltage belongs to the signed orbit of one of the two checked twists. In the latter case an explicit twice-scale square is checked in each nonzero local lift. This is the mechanism in [the first degree-81 family](../erdos-gyarfas-petersen-degree81-first-family/PROOF.md). No sampling is used: the union of the sufficient conditions is computed as a bitmap on all 43,046,721 ternary 16-tuples.
2. **Residual voltages.** Check each supplied permutation against the directed adjacency set of the 30-vertex graph. Pull back along it, read the resulting voltage on the 16 oriented fundamental cycles, and allow simultaneous sign reversal (relabel the sheets by negation). For every retained representative the verifier rebuilds the actual 90-vertex second-stage graph and checks a doubled square there. The union of the verified representative orbits must contain every uncovered tuple from case 1. Neither group order nor completeness of the supplied automorphism list is assumed.

| First-stage representative | Local charts | Residual voltages | Checked representatives | Scale 4 | Scale 8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5 | 132 | 17,040 | 1,492 | 1,421 | 71 |
| 10 | 207 | 57,440 | 1,748 | 1,383 | 365 |

The [scale-independent doubled-square theorem](../erdos-gyarfas-petersen-degree27-doubled-square/PROOF.md) guarantees a simple dyadic cycle after the remaining two cyclic three-cover steps, without additional restrictions on their voltages. The result extends the verified degree-81 closure to three specific first-stage families (5, 9, 10), not all degree-81 covers.

Run `python verify.py` for the exact local replay, including all 3,240 residual witnesses. The finite verification in this packet is standalone Python, not end-to-end Lean.
