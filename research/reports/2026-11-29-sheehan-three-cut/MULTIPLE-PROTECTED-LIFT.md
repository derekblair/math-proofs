# Multiple protected intervals can encode arbitrary forced edges in a cubic graph

2026-12-03. This is a sharp limitation of the [single protected red interval argument](ODD-COVER-PROTECTED-PATH.md), not a counterexample to Sheehan's conjecture. Even two disjoint intervals need not admit a simultaneous alternate despite an exact odd-degree cover of all remaining vertices. In fact protected-interval counting can realize every planted cubic forced-edge instance.

## An exact lifting theorem

Let G₀ be a finite simple cubic graph with a specified Hamilton cycle H₀ on n vertices. Its complementary edges form a perfect matching M. Choose a nonempty set S⊆E(H₀) of s required red edges, with no assumption that the selected edges are disjoint.

There is a simple quartic graph G with a specified Hamilton cycle H and s pairwise vertex-disjoint red paths P_e on H such that:

1. Hamilton cycles in G containing all path edges of every P_e are in bijection with Hamilton cycles in G₀ containing S.
2. After deleting all protected path interiors from the new complementary blue factor, its surviving edges are exactly M on the n old vertices. In particular, every old vertex can be made odd in the trimmed graph and there are no odd nonport blue components.
3. The construction has 3n/2+4s vertices and can be carried out in polynomial time. The protected paths may be made arbitrarily long.

To build H, replace each selected edge xy by x–a_e–(internal path)–b_e–y, where a_e,b_e are new ports. Let the number of internal new vertices be K=n/2+2s, distributed with at least two on each protected path P_e from a_e to b_e. Keep M as a blue matching on the old vertices. Each old vertex now lacks one blue incidence, each new port lacks two, and each new interior vertex needs two. There are exactly 2K external blue stubs, in groups of size at most two. Arrange the groups contiguously and pair stub j with stub j+K, j=0,…,K−1, giving pairs with distinct external endpoints.

Assign one pair to each interior vertex so that neither endpoint is its red neighbor. A pair excludes at most two interior vertices (an external vertex has at most one interior red neighbor). An interior vertex is red-adjacent to at most one port, because the interior contains at least two vertices, and hence excludes at most two pairs. In the bipartite assignment graph both sides have minimum degree at least K−2≥K/2 (n≥4 and s≥1). This ensures a perfect matching by Hall: a nonempty set of at most K/2 left vertices already has enough neighbors, while for a larger set every right vertex has a neighbor within it. Connect each interior vertex in blue to its assigned endpoints. The result is simple, blue has degree two, and there is no red-blue overlap. All added blue edges have an interior endpoint, giving property 2.

In a Hamilton cycle containing every P_e, every interior vertex already uses two red edges. None of their blue incidences can appear. Each protected port therefore must use its one remaining external red edge. This forces the whole expanded chain for each e∈S. Contract all expanded chains back and recover a unique Hamilton cycle of G₀ containing S. Conversely every such Hamilton cycle expands uniquely, proving the bijection. To lengthen one protected path, insert consecutive groups of five new red vertices in an interior red edge, and give each group its own blue five-cycle using step 2 modulo 5. The new blue edges cannot appear in a protected cycle and this preserves the same bijection.

## Two intervals already invalidate direct parity multiplication

Take G₀=K₄ with cyclic red order 0,1,2,3 and fix the two adjacent edges 01 and 12. They occur together in only the planted Hamilton cycle: through vertex 1 they force the arc 0–1–2, and the only remaining vertex is 3. The lift has n=14 and makes the two protected intervals vertex-disjoint. In fact the following replay-generated labeled instance has 250 Hamilton cycles in total, exactly one preserving both paths:

    R = [0,4,5,6,7,8,9,1,10,11,12,13,2,3] cyclically
    P1 = [4,5,6,7,8,9], P2 = [10,11,12,13]
    F = [(0,2),(1,3),(3,5),(10,5),(4,6),(13,6),(4,7),
         (13,7),(2,8),(10,8),(1,11),(9,11),(0,12),(9,12)]

Removing both interiors leaves the blue matching (0,2),(1,3) and four isolated ports. Contracting each protected path to a degree-two vertex gives the stipulated odd cover of the four old vertices. Nevertheless the alternating-cycle parity with **both** mixed-port requirements is odd. [Cameron–Thomassen](https://doi.org/10.1016/j.jctb.2019.12.003) forces evenness for one specified edge through the odd cover, not after intersecting two independent edge requirements. Suppressing the two degree-two vertices transports the simultaneous requirement back to the adjacent cubic edges. No inference about all unprotected Hamilton cycles follows from the failure of the protected count.

Run node check-multiple-protected-lift.js. Separate cycle enumeration on the two actual graphs checks the entire contracted cycle set in 230 cases, 485 marked Hamilton cycles and 82 uniquely marked instances. It checks the explicit 250-to-1 instance and pad variants of sizes 24,34,44,84. The result is written and replayed, not end-to-end Lean verified. No priority claim or general computational-hardness claim is made.
