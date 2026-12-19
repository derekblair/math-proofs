# Lean verification: cyclic deletion-block inequality

For four arbitrary finite vertex sets cyclically indexed, Lean verifies that the size of their union plus the sum of the four consecutive pairwise overlap sizes is at most the sum of the four set sizes plus the size of their full common intersection. This is the actual finite-set inequality used to budget the square deletions, not just a numerical endpoint. In particular the common intersection is counted as it is; no bound on the number of cones is embedded in this theorem.

The proof checks the 16 pointwise membership patterns, then sums over the ambient finite type. It does not check the graph-specific anchor selection, identification of overlap witnesses, or the full order-64 graph theorem.

Run `lake env lean SquareDiscard.lean` in the pinned Mathlib project (Lean v4.27.0, Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900).
