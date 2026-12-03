# One full first-stage family of degree-81 three-primary Petersen covers

**Theorem.** Every connected 81-sheet Petersen cover with 3-group monodromy that factors through the cyclic three-cover with normalized chord voltage (0,1,1,1,1,1) contains a simple dyadic cycle. This is representative 9 in the [13-class first-stage classification](../erdos-gyarfas-petersen-nine-sheet-three-primary/PROOF.md). An isomorphic first-stage cover is equally suitable.

Factor the degree-81 cover into four cyclic three-covers, choosing the specified first stage. Write G₁ for that 30-vertex graph. In G₁ a doubled square is a pair of disjoint 8-cycles joined at opposite vertices by two disjoint connector paths of total length eight. Each embedded doubled square has three natural voltage coordinates: the differences between its two routes around each of the two cycles, and the surviving return on an outer circuit. The checker verifies 495 such embeddings and computes their three local voltage coordinates as signed linear forms on the 16 chord voltages of G₁.

For any normalized second-stage voltage, one of the following sufficient conditions is guaranteed by the finite cover:
- Some embedded doubled square has all three local voltages zero; it lifts isomorphically to the second-stage graph.
- One with equal connector lengths has a local voltage equal, up to inversion, to (1,1,0) or (1,2,2). The checker reconstructs these two actual cyclic lifts and verifies an embedded doubled square at twice the scale in each.

For the exact coverage check, each of the three local coordinates has three residue bitmaps indexed by the full ternary 16-tuple. Intersect the three relevant equality bitmaps for each allowed local voltage and take the union over all 495 embeddings. Equality to the all-ones bitmap proves coverage of all 3^16=43,046,721 second-stage voltages. This computation checks the literal gadget adjacency, opposite endpoints, connector disjointness, and all three signed voltage coordinates.

In either case, the second-stage graph contains a doubled square. There are two cyclic three-lifts left, so the [scale-invariant doubled-square theorem](../erdos-gyarfas-petersen-degree27-doubled-square/PROOF.md) gives the desired simple cycle. The proof does not assume regular monodromy or otherwise restrict the remaining voltages.

Run python verify.py for the complete exact replay. Other degree-81 first-stage families, and general higher-degree covers, are not settled by this result. The new finite check is independent Python rather than end-to-end Lean.
