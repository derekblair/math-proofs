# All-square weak-domination obstruction over arbitrary quartic skeletons

December 7, 2026. A general infinite family of maximally vertex-connected simple quartic Hamiltonian graphs, with all complementary components quadrilaterals, which defeat even Thomassen's weak domination premise while possessing exponentially many Hamilton cycles. This is a structural boundary for a proof method, not a counterexample to Sheehan.

## The block

On local vertices 0,…,7 put red path edges on the paths

    (0,1), (2,3,4,5,6,7),

and blue squares (cyclic lists)

    (0,3,1,5), (2,6,4,7).

Four ports are 0,1,2,7, each of local degree three; all other vertices have degree four. The remaining degree at each port will be a red seam edge. Blue edges remain entirely within blocks.

Two exact elementary facts hold:

1. A selection S of local vertices that is red-independent and weakly blue-dominating with respect to all INTERNAL red edges must be one of

       empty, {0,2,5,7}, {1,2,5,7}.

   That is, for every internal red edge xy, selecting x requires y unselected and adjacent to some selected blue neighbor, and conversely. All 256 masks are checked directly. Each nonempty state selects precisely three of the four ports.

2. For every deletion of k≤3 local vertices, every nonempty connected component of the surviving local graph contains at least 4−k surviving ports. For k=0,1 this also implies the surviving graph is connected, since there are at most four ports and each component would need at least three. For k=2,3 the exact component-port bound suffices. The graph is not itself 3-connected: deleting 3 and 5 separates the two red paths' parts; both resulting components have two surviving ports. The verified condition is stronger than merely requiring each component to have one port.

## No weak domination for arbitrary port matchings

Take any number m≥1 of disjoint copies of the block, and connect each port to exactly one other port with a red edge. Assume the resulting red edges give a Hamilton cycle (or simply a red 2-factor for this obstruction). For any red-independent weakly blue-dominating set S, each nonempty block selects exactly three ports by fact 1. Every selected port has a red seam neighbor that is unselected and has a blue neighbor in S. The blue factor is internal to each block, so this seam neighbor belongs to another nonempty block (or the same one if within-block matching is allowed). Every nonempty block has just one unselected port. Distinct selected ports have distinct seam neighbors since seams form a matching. If m' blocks are nonempty, there is therefore an injection from 3m' selected ports to at most m' unselected ports. This forces m'=0. There is no nonempty red-independent weakly blue-dominating set, independent of which ports are matched.

## Hamiltonian lifts of arbitrary 4-edge-connected quartic multigraphs

Let M be any loopless connected 4-regular multigraph with m≥2 vertices, and replace each vertex by a copy of the block. Choose any Euler circuit of M. At each vertex the circuit makes exactly two visits, pairing its four incident edge ends into two incoming/outgoing pairs. Assign one pair to the red path (0,1), the other to (2,3,4,5,6,7), with corresponding entrance and exit ports. Replace each labelled edge of M by a red seam between its assigned ports. The resulting graph G is simple: there are no base loops, each seam joins distinct blocks, and distinct edges use distinct ports at each endpoint, even for parallel base edges. It is quartic, and the Euler circuit lifts to the red Hamilton cycle H traversing both disjoint paths in every block once. Its complementary factor comprises exactly 2m quadrilaterals.

At each block independently replace the two red paths by

    (0,3,1), (2,6,5,4,7).

These are two vertex-disjoint spanning paths of the block, with the same pairs of endpoint ports; each step is an actual block edge. The Euler itinerary and seams are unchanged, so every choice of original/replacement at the m blocks gives a Hamilton cycle. Their edge sets differ on every block with differing choice. Hence G has at least 2^m distinct undirected Hamilton cycles.

If M is additionally 4-edge-connected, G is 4-vertex-connected, which is the maximum possible for a quartic graph. To prove this delete at most three vertices from G. Each deleted port can kill at most one seam. If all surviving blocks are connected, contracting them gives M with at most three edges deleted, hence connected.

Otherwise there is one disconnected surviving block U, with k≥2 deletions by fact 2, and all other blocks suffer altogether at most 3−k≤1 deletion and stay connected. Remove U's vertex from the base skeleton. The resulting multigraph stays connected after deletion of at most one edge: for any bipartition A,B of its vertices into nonempty sets, each of the cuts in M has size ≥4. Adding those inequalities gives 2 e(A,B)+4≥8 since U has degree four. Thus e(A,B)≥2. The singleton base remainder is connected trivially. All outside surviving blocks consequently form one connected graph. Every component in U has ≥4−k surviving ports. The at most 3−k outside removed vertices can disable at most that many of these seam endpoints. At least one seam from each component therefore attaches to the connected outside graph. This proves the claim. A four-edge cut around each block also shows this construction does NOT guarantee cyclic cut size six; the claim is exactly 4-vertex-connectivity.

Thus the weak-domination method can fail at maximum graph connectivity, for arbitrary numbers of even blue components, despite exponentially many alternate Hamilton cycles, over an arbitrary 4-edge-connected quartic skeleton. Double-edge cyclic rings give a simple instance for every m≥2. Unlike a single two-edge seam chain, no vertex separator of order <4 exists.

## Scope of the preceding exact-two-square frontier

The earlier one-square extension works with arbitrarily many triangles. The literal five-component graph in TRIANGLE-SQUARE-DOMINATION.md refutes a two-square weak premise with three triangles. This new construction has all quadrilaterals (2m of them), not two squares plus arbitrarily many triangles. The latter extension remains open in this research. A preliminary finite search of simple repetitive triangle-layer templates found no extension; no universality or impossibility claim is made from that search.

## Verification

SquareBlockObstruction.lean kernel-checks the exact local states by literal masks, the three-selected-port property, the component reachability/port inequality for each deletion of up to three local vertices, and the final arithmetic contradiction. All axioms are standard propext and Quot.sound only, no sorry/native_decide. A breadth expansion of length eight checks the component of every surviving root in an eight-vertex block; independent replay does literal BFS. The assembly/Euler and graph connectivity deductions are written, not end-to-end Lean.

square-block-obstruction-replay.cjs independently checks 512 local root/deletion combinations, 18 explicit graph lifts (unions of two random labelled base Hamilton circuits, orders of base 2…7), 187,320 triple vertex deletions, 756 distinct Hamilton replacement cycles, and 317,661 red-independent nonempty masks on the smallest lifts, all failing weak domination. All pass. Neon authenticated Gemini 4 Neon XHigh interactive was restored after its quota reset; asked a public abstract exact-two-square question, but exceeded the time bound and was interrupted before final response, not a completed review.

Background: Thomassen's weak sufficient condition stated as Lemma 14 of Jooken–Zamfirescu https://arxiv.org/html/2606.02279v1; Independent Dominating Sets and Hamiltonian Cycles studies random square factors for strong domination, https://doi.org/10.1002/jgt.20205. This is an explicit arbitrary-skeleton weak-domination obstruction. No absolute priority claim or unrestricted conjecture resolution.
