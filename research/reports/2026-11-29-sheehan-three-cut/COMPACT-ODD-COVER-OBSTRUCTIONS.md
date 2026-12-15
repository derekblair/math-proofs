# Small highly connected obstructions to one-interval suppression

The infinite construction in [ODD-COVER-HIGH-CONNECTIVITY-LIMIT.md](ODD-COVER-HIGH-CONNECTIVITY-LIMIT.md) has particularly small companions. Give the red Hamilton cycle as the natural circular order in each case. The blue cycles below partition the vertices. Both graphs are simple, quartic, and have minimum **nontrivial** cut size six (both sides of a nontrivial cut must have at least two vertices). Both nevertheless fail the zero-defect test at every eligible red interval. They are not counterexamples to Sheehan.

## 14 vertices

The blue cycles in cyclic order are `(10,8,12)`, `(7,5,2)`, `(13,4,1)`, and `(0,6,11,3,9)`. A different Hamilton cycle is `(0,1,2,3,4,5,7,6,11,10,9,8,12,13,0)`. Literal replay checks 8,177 nontrivial cuts, one per complementary pair, all 168 red-interval defects, and counts 241 distinct undirected Hamilton cycles. The minimum defect is one. No claim that order 14 is minimal.

## Symmetric 15-vertex example from interactive Neon XHigh

The five blue triangles are `{3i, 3i+2, 3i+10} mod 15` for i=0,…,4. This was proposed independently by the model in an isolated public graph-theory session. We replayed all 16,368 nontrivial complementary cut pairs, all 195 red interval defects, and all 331 undirected Hamilton cycles. Minimum cut and defect are again six and one. The model's explicit alternate `(0,2,1,8,6,7,14,12,13,5,3,4,11,9,10,0)` passes literally.

There is also a short structural reason the 15-vertex example evades the interval test. Color each vertex by its triangle, and let S_i be the prefix parity of colors in F₂⁵ modulo the all-ones vector. The 15 cyclic S_i are pairwise distinct (verified by the replay), with S_15=S_0 because each color occurs three times. If a nonempty red interval interior is suppressed, let the strictly outside vertices form a cyclic arc [a,b), with flanking ports a−1 and b. Its color parity must, for zero defect, be supported only on the two port colors, since any other surviving triangle fragment is one nonport component. Its quotient parity is S_a+S_b; the two port increments are S_{a-1}+S_a and S_b+S_{b+1}. The four choices force an equality among these four distinct prefix states; the indices are distinct when the suppressed interior is nonempty and the strictly outside arc has size 1 through 12. An empty interior leaves five odd triangles of which the two ports meet at most two. This is the model's dead-end diagnosis, not a proof of existence for a general graph.

Run `node check-compact-odd-cover-obstructions.js`. This independently enumerates cuts, defects, and Hamilton cycles. It is distinct from the fast interval scanner.

The 14-vertex graph and Boolean checks for quarticity, all nontrivial cuts, every interval defect, and the distinct Hamilton witness also compile in [CompactOddCoverObstruction.lean](CompactOddCoverObstruction.lean) with Lean 4.36.0. Both large finite assertions use kernel reduction (`by decide`, never `native_decide`); their axiom audit lists only `propext`. Quarticity and the alternate witness have no axioms. The JS independently validates the graph and translates the computed cut and defect checks into the same interpretation; the 15-vertex construction and the general theorem are not included in that Lean certificate.
