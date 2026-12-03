# Every nine-sheet cover of the Petersen graph with 3-group monodromy has a dyadic cycle

**Theorem.** Every connected nine-sheet cover of the Petersen graph with monodromy a 3-group contains a simple cycle of length eight or sixteen. Its monodromy may have class three and the cover need not be regular. Consequently an arbitrary finite connected nilpotent Petersen cover whose odd component has nine sheets and only 3-primary monodromy has a simple power-of-two cycle, by restoring the normal Sylow-2 orbits.

## Break the degree-nine action into a tower

Write the transitive action of the 3-group P on the sheets as its coset action for a stabilizer H of index nine. Any maximal subgroup K of P containing H has index three, and H has index three in K. Since index-three subgroups in finite 3-groups are normal, the corresponding covering factors are two successive cyclic three-covers. The intermediate cyclic cover therefore has 30 vertices and 45 edges. No assumption about P being abelian or about H being normal in P is used.

A cyclic three-cover is described by one additive F3 voltage per oriented edge, with reversal negating it, up to vertex switching. After fixing a spanning tree and switching its voltages to zero, the remaining edge voltages give one coordinate per chord. For Petersen the rank is six and the first cover is connected precisely when its voltage is nonzero. Graph automorphisms and inversion of the cyclic voltage preserve the covers. The replay explicitly computes all 120 Petersen automorphisms and their action on the normalized voltage vectors (switching the relabeled tree to zero again). It verifies that the supplied 13 representatives cover all 728 nonzero first voltages.

## Hyperplanes of short lifted cycles

For each of the 13 first-stage graphs, use the deterministic spanning tree specified in the checker. Its rank is 45−30+1=16. The second stage is described by 16 arbitrary ternary chord voltages. For each supplied simple circuit of length 8 or 16, the checker recomputes its signed chord-incidence vector v in this basis. That circuit lifts to a closed circuit of the same length if the second-stage voltage w satisfies v·w=0 in F3. The lift is simple because its projection is simple.

The 13 certificate families include 505 explicit circuits in total, 36 to 41 per first cover. The checker verifies actual graph adjacency, no repeats, the literal length, and the signed incidence on each circuit. For each family, the 16-dimensional voltage space is exhausted by their zero hyperplanes. It verifies this with an exact integer bitmap: for a vector v, maintain one bitmap per possible partial dot product 0,1,2. Appending voltage digit j makes each old bitmap part of the new residue shifted by j·v_i and by the corresponding ternary index stride. The three disjoint index blocks cover every ordered voltage assignment. Union the zero bitmaps of all supplied circuits and verify equality to the all-ones bitmap of length 3^16=43,046,721. This also safely includes the trivial, disconnected second voltage. For every connected second cover, a short same-length simple lift follows.

## Scope and replay

Run python verify.py. It independently reconstructs the base and first covers, recomputes the automorphism classification, and checks all 505 circuits plus the full bitmap unions. The proof does not assume an intermediate voltage is known to the user. It does not claim the same result when extra odd-primary factors enlarge the cover, or for higher-degree 3-group covers. The finite check is exact Python; no end-to-end Lean verification is claimed.

## Compact certificate

The alternative file compressed.json supplies only 87 circuits. For each of the 13 intermediate covers, all its listed chord-incidence vectors are expressed in a supplied subspace of rank at most five. To check coverage it suffices to run the 3^r possible values on the r supplied basis vectors, since evaluation by any second-stage voltage restricts to a linear functional on this subspace. Each such value assignment annihilates at least one listed cycle. The checker verify_compressed.py recomputes the actual cycle incidence vectors, their basis combinations, and these small blocking checks independently of the full bitmap. The corresponding Lean module checks the supplied graph circuits, their incidence relations, and the blocking implication for arbitrary voltages. The identification and spanning-tree normalization for arbitrary cyclic covers are explained above, outside that module.
