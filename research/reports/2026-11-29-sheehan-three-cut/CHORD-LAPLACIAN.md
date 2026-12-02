# A binary Laplacian tests protected simple switches

Fix a red Hamilton cycle C of a simple quartic graph, a protected red edge e, and a nonempty blue matching B in the complementary 2-factor. Its active endpoints must form even-length runs in the red path C−e. This is equivalent to the existence of a red matching R covering exactly those endpoints without using e: match adjacent vertices within each run. Every run is a path and this matching is unique.

Compress the endpoint order cyclically. The consecutive pairings alternate around the circle: one is R, and the other, T, is obtained by suppressing the retained red paths in C−R. Counting components with parallel edges retained, R∪B is the alternating symmetric difference, and T∪B is the compression of the replacement spanning 2-factor. A protected *simple* switch requires both to be connected.

Draw the blue pairs as chords in the red endpoint order and let Γ[B] join two chords if their endpoints strictly alternate. Let L be the Laplacian of Γ[B] over F₂. Then
```
c(R∪B) + c(T∪B) = 1 + nullity_F2(L).
```
Hence B with the even endpoint-run property gives a protected simple switch **if and only if** Γ[B] has an odd number of spanning trees. One binary Laplacian cofactor tests both connectivity conditions and is independent of the cut orientation. The empty matching is excluded. This covers all complementary factors, but does not assert that a passing matching exists.

## Arc-label proof

After compression, alternate the R and T colors around the arcs between consecutive endpoints. Assign a bit z_i to the arc leaving endpoint i. At each blue chord require equality between its two incident R bits and equality between its two incident T bits. This legal label space has dimension c(R∪B)+c(T∪B), since labels are equal precisely within each component of the corresponding color pairing with B.

At endpoint p of chord b, define the jump w_b=z_(p−1)+z_p. The same-color equalities make the jump independent of the endpoint chosen. Conversely a choice of all jumps and the initial arc bit determines all labels by propagation, closing consistently around the circle because each jump appears twice. For chord endpoints p<q, the arc label difference z_p+z_(q−1) equals the sum of w_f over chords f crossing b: wholly interior chords appear twice. If p and q have opposite parity, those two arcs have the same color and that sum must vanish. If p,q have the same parity, compare z_p with z_q, adding w_b. The other same-color equality in both cases follows from equal endpoint jumps. Since the crossing degree of b has the parity of q−p−1, these conditions are exactly Lw=0. The initial arc bit contributes one free dimension.

The matrix-tree theorem gives the cofactor criterion. Equivalently the Laplacian kernel dimension is the number of components of Γ[B] plus its binary bicycle-space dimension, from the incidence matrix mapping kernel vectors to cuts that are also cycles. This is a specialization of extended circuit-nullity identities, not a new general Cohn–Lempel theorem. For background see [Traldi, Binary Nullity, Euler Circuits and Interlace Polynomials](https://arxiv.org/abs/0903.4405) and [Traldi, Circuit Partitions and Signed Interlacement](https://cdm.ucalgary.ca/article/view/62407).

## Search and structure

The crossing graph is induced by the chosen blue edges in the original red cyclic order; no recomputation after endpoint compression is needed. For a guessed chosen root ρ, pad the active non-root cofactor on all blue edges with identity rows and columns for inactive labels and the root. A live row's diagonal is parity of all active crossing neighbors, including ρ, and its active non-root off-diagonal entries are crossing bits. This known-size matrix K is invertible exactly when the cofactor is nonzero. Selection constraints require equal red and blue selected degree, each 0 or 1, and no selected e. Adding a matrix inverse Y with binary equations KY=I gives a polynomial-size XOR/AND encoding; selecting the least active root avoids duplicates. No solver-level performance or existence claim.

A tree crossing graph suffices, as does a connected cactus with only odd cycles, because tree count factors across blocks. For k=2 chords a crossing is required; for k=4, the only passing connected graph types are the two trees and a triangle with a pendant edge. With at least two chords, the compressed cycle pairings R,T and B give a perfect 1-factorization, so C∪B is a subdivision of a [Kotzig graph](https://arxiv.org/abs/1701.05844).

Run `node chord-laplacian-replay.js`. Exact exhaustive replay compares the full component count identity and cofactor against literal traversals on all 2,173,624 chord diagrams through eight chords, and does literal BFS on the two prior 16-vertex graph fixtures. It checks every choice of active root in the padded encoding on their 241 admissible candidates (1,224 padded-rank checks). The theorem and search encoding are not Lean-formalized. No discovery-priority or Sheehan resolution claim.
