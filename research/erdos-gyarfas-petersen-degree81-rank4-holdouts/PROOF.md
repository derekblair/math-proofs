# Rank-four cores close two further degree-81 Petersen families

**Theorem (exact computer-assisted).** Every connected 81-sheet Petersen cover with 3-group monodromy that factors through first-stage representative 3 or 4 contains a simple dyadic cycle. The representatives are the zero-based indices of the [13-class list](../erdos-gyarfas-petersen-nine-sheet-three-primary/PROOF.md), obtained by spanning-tree voltage normalization and isomorphism up to a relabeling of the Petersen graph.

Refine the subgroup chain above the first-stage factor into three cyclic three-cover steps, as in [the two-family packet](../erdos-gyarfas-petersen-degree81-two-more/PROOF.md). The first-stage graph has 30 vertices. Check the literal local doubled-square charts against adjacency and compute their sufficient conditions as a bitmap of all 43,046,721 second-stage voltage tuples. Partition the remaining assignments by the supplied adjacency-verified first-stage automorphisms and sign reversal. Each representative is checked in the actual 90-vertex second-stage graph.

| First-stage representative | Local charts | Uncovered voltages | Signed representatives | Doubled squares | Rank-four holdouts |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 328 | 8,736 | 617 | 616 | 1 |
| 4 | 108 | 92,428 | 4,066 | 4,065 | 1 |

The standard [two-lift doubled-square theorem](../erdos-gyarfas-petersen-degree27-doubled-square/PROOF.md) handles every doubled-square witness. In the remaining graph from each family, the verifier checks a subdivision of a weighted compact multigraph with six branch vertices and nine edges. It checks the actual paths, pairwise internal disjointness, distinct branch endpoints and graph adjacency, so compression does not discard any constraint needed to expand a cycle. The two remaining cycles-of-cover layers can now be checked on the compact multigraph. Replacing a subdivided path by a weighted edge records its length; the induced sheet transition along the path is the composition of its edge transitions. The path lifting is unique, and distinct compact edge paths remain internally disjoint in every lift. Thus a simple compact circuit expands to a simple cycle of the stated weighted length.

The first compact cyclic lift has rank-four voltage space. Zero voltage gives three disjoint copies of the core, so it suffices to prove every single lift of the core then has a dyadic cycle. Each nonzero first voltage is normalized up to sign; its first graph is connected and has voltage rank 10. For each first graph (and the zero-first reduction), enumerate the simple compact dyadic circuits and union the exact zero-voltage bitmaps of their signed chord forms. A circuit with zero voltage lifts without changing its length. Every remaining nonzero second assignment, again normalized up to sign, has an explicit cycle whose ordered edge IDs are checked in the actual second weighted lift. The residual witness counts by length are:

| First-stage representative | Residual exact checks | Length 16 | Length 32 | Length 64 | Length 128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 443 | 336 | 107 | 0 | 0 |
| 4 | 130 | 76 | 50 | 3 | 1 |

Run `python verify.py` for the standalone exact replay. This is not end-to-end Lean verification. Together with the earlier packets, six first-stage representatives (2, 3, 4, 5, 9 and 10) are closed. Neither the full degree-81 case nor the general Erdős–Gyárfás conjecture follows.
