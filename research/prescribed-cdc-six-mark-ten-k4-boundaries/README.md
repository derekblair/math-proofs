# The three remaining K4-boundary ten-signature types

Appendix to the independently enumerated double-rare robust balanced theorem. It gives the same guarantee (any balanced six-label loads for a robust actual physical tree with ten pair-only disjoint twigs) for three further missing support types:

| Type | Five missing pairs | Special marks | Actual short stencils |
|---|---|---|---:|
| 4 | 01,02,03,12,14 | 0,1 | 14 |
| 8 | 01,02,03,14,24 | 0,4 | 12 |
| 10 | 01,02,03,14,45 | 0,4 | 12 |

The selected supports on the other four marks form K4 in every case. In type4 both special marks have degree two and their ordinary neighbour sets meet in exactly one mark. Together with earlier types3 and7 this accounts for all overlap sizes of two neighbour pairs (two, one, zero).

Types8 and10 instead contain a selected edge joining both special marks, say r=0 and s=4. The four special-edge hues are a on rs, b on the other r edge, and c,d on the other two s edges. In the projection onto r,s their four switch columns are (a,a),(b,0),(0,c),(0,d). The projection has rank four exactly if a != b and c != d: the first row coordinates force the first two coefficients zero iff a and b are distinct independent hues, then the second row decides the last two. If either equality holds the rank is less than four. Bare K4 columns are in the projection kernel; hence full rank of all ten holds exactly for both pair inequalities and bare K4 rank six. This is precisely the abstract tag predicate from the preceding atlas, with pairs {(rs),(other r)} and {(other s),(other s)}. BoundaryRank.lean independently checks both boundary projection models in ordinary Lean.

Thus all three types inherit the same nine maximal abstract geometries. For the eight with a locked rooted K4 block, its exact fixed-stem four-mark transfer and robust three-relative lift apply unchanged. The only geometry needing separate physical labels is the exceptional maximal cube with exactly one length-one shaft and all other shafts length zero. Root its full ten-control core at the offshoot of that shaft, unfold all 384 abstract relabelings and quotient by the two actual mark automorphisms in each target type, using the explicit K4/double-pair tag bijection. Exactly the physical stencils above result. Their literal relative profiles are all 1024 six-mark output vectors of the prescribed total at each individual nonzero stem. A 3- or 4-row rank-nine affine certificate proves this for each stem-one model (and by palette bijection for any other stem). All 38 are checked in ordinary Lean, with an independent direct tree recursion at all 3 stems.

This appendix uses the exact atlas and graph proof in Prescribed-CDC-Ten-Double-Rare-Robust-Balanced.tar.gz, SHA-256 918cf7aad34ff6c5b51f4e14c3b41fc81f49b14f7f451548bc2ea0fd31dfa89c. Replay regenerates the extra 38 physical cases and checks their certificates; optional one or two preceding maximal atlas-row paths verify the all-short origin via canonical complete split keys. The independent external atlas, tree and rank arguments are not asserted to be a single Lean theorem. The three missing-graph types having a signature-isolated or degree-one mark are still not resolved by these K4 arguments.
