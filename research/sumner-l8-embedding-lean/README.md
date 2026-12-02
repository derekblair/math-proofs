# The last eight-leaf order-18 placement under minimum semidegree 15

The [Lean source](../../lean/Mathproofs/Combinatorics/TournamentL8Embedding.lean) attempts the actual grouped 18-vertex placement in a 34-vertex tournament of minimum in- and outdegree at least 15. It chooses the high-outdegree anchor, greedily places all eight distinct torso vertices, chooses the outward hub, and derives both Hall pools and the disjoint leaf sets. The grouped witness specifies all 17 directed arcs and excludes collisions among the torso, hubs, and leaves.

This does not formalize the score-exclusion certificate that reduces the final row to this semidegree hypothesis, a numbered `Fin 18` embedding, or the whole [order-18 result](https://github.com/derekblair/math-proofs/pull/266). Lean verification is tracked at the exact PR head; no success is inferred from the source alone.

From `lean/`, run `lake build Mathproofs` and `lake env lean Mathproofs/Combinatorics/TournamentL8Embedding.lean`. The second command prints all three axiom audits for the added declarations.
