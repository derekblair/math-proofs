# A kernel-checked barrier to every single kept-matching dual

This refutes the universality of the **single-matching sufficient certificate** in FixedFirstBlueSupportParity.md, not Sheehan's conjecture and not the stronger matching-supported alternate conjecture. It is a proof-method counterexample with an explicit matching-supported second Hamilton cycle.

## Exact order-30 fixture

Red is the natural cyclic order on 0,...,29. Blue is the ten disjoint triangles:

(20,7,10) (11,26,9) (4,28,22) (18,14,24) (8,19,0) (23,12,3) (6,13,1) (27,21,17) (15,2,29) (16,25,5).

A blue matching M may leave any vertices unmatched. For a directed red first edge s→t, write w0 for the other red neighbor of s. The single matching dual requires w0 covered by M and **no simple alternating path beginning s,w0,mate(w0), alternating red edges and edges in M, ending with a red edge at an M-unmatched vertex not adjacent to s**. The starting removed red edge is prescribed. This condition implies a second Hamilton cycle with matching blue support by the fixed-first-edge parity theorem, but is NOT universal.

**Theorem (fully kernel checked for this literal graph).** For every valid blue matching represented by a mate map f:Nat→Nat with sentinel 30, every s<30 and either cyclic red neighbor w0 of s, if f(w0)≠30 then there exists a forbidden simple alternating path as above. In Lean, see `FixedFirstBarrier.forbidden_path_exists`, with `FullM`, `pathOK` and all literal neighborhoods in the same file. Thus no single kept matching can be a direct certificate at any orientation on this graph.

The graph is quartic and simple (finite adjacency checks). It does contain a second Hamilton cycle with just two blue edges, namely order `0,1,...,21,27,26,25,24,23,22,28,29` closed back to 0. The removed red edges are 21--22 and 27--28, and blue additions 21--27 and 22--28 are disjoint. Lean checks the planted and alternate tours and exact blue-edge list.

## Complete forced-matching tree certificate

Fix an initial red edge s-w0 and either of the two blue mates of w0. Maintain a partial matching m. If an explicit simple alternating path ends at a forbidden unmatched vertex w in this partial matching, then every completion M extending m still contains all its matched path edges. If w remained unmatched in M, the same path witnesses failure. Hence a successful completion must pair w to a blue neighbor that is free in the partial matching. If no such neighbor exists, reject the partial assignment; otherwise branch over ALL currently available mates. Since the blue factor consists of triangles, a partial matching either has no selected edge in w's triangle (exactly two choices), or the other two vertices are already matched (zero choices). This is an exhaustive branching proof, not a sampling argument; it covers matchings with empty triangles as well as maximum matchings.

The certificate has 120 roots (every directed red removed edge and either blue mate), 4,428 nodes, 2,274 rejecting leaves, depth≤8, and 43,938 explicit alternating path-edge checks. Independent JS verifier checks simple distinct bounded vertices, actual red/selected-blue steps, forbidden terminal, full branch coverage, and exact root list. It does not trust search pruning. The Lean checker verifies all 120 roots by `decide` (kernel reduction), then proves a general extension lemma for all partial mate maps, inductively proves `tree_no_completion`, checks exhaustive root coverage, and derives `no_direct_dual` and `forbidden_path_exists` for every valid full matching. Combined Lean Std file verified on Bakkie (all checks and the final quantified theorem in one run); axioms propext, Classical.choice, Quot.sound only; graph_check no axioms, alternate_ham / alternate_blue propext only. No sorry/native_decide or external trusted certificate solver.

## Additional search evidence (not universal)

- A stronger simple *walk* criterion that permits repeated vertices can be separated even at n=30: two [3,3,24] blue-factor instances exhaustively fail the walk search (29,628 and 22,035 search nodes), yet each has a successful exact simple-path certificate.
- Larger 120 seeded examples n24..72: walk propagation found 80 certificates, exact simple and improved per-orientation matching propagation 25 more; 11 exhaustive failures (all n48 triangle factors), 4 capped, not claimed negative. Triangle-factor search n12,15,18,21,24,27: 30 successes each; n30: two exhaustive failures after 17 successes. These are seeded samples, not exhaustive graph orders.
- The counterexample motivates the **general linear combination** of matching evaluation weights, and/or exact connected path columns, rather than one matching. The full Sheehan conjecture remains open. No novelty priority claim: classical Thomason rotation parity drives the sufficient condition, and current public literature review did not verify a prior statement of this particular strengthened certificate.
