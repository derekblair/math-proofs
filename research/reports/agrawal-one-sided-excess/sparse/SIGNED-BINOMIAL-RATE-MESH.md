# Lean verification of the complete one-sided rate mesh

The formal theorem `AgrawalIV1.signedBinomial_from_node_budgets` upgrades bounds at the 17 explicit residual-rate nodes to every rate from 1/169 through 1, including the near-untilted anchor. It applies to any fixed sign-filtered count sum, and in fact to any fixed finite set of counts when the corresponding node bounds hold. It does not assume convexity of the target alone: each chord is controlled by the same supporting tangent at both endpoints. The final interval uses the 1/16 bound at 7/8 and the exactly zero excess at 1.

The numerical mesh is represented by adjoining integer intervals at common denominator 119246400. Lean checks their coverage, both tangent endpoint inequalities for all pairs, and the anchor exactly.

Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`: run `lake env lean SignedBinomialRateMesh.lean`. SHA-256 of the successful source: `15d749bf6531402be508e64d4c6ad59411a7422935923570bb823e7cc0ed46a3`, 15,661 bytes, exit 0. The end theorem reports only `propext`, `Classical.choice`, and `Quot.sound`.

This discharges interpolation once numerical node bounds are supplied. It does not certify the required node bounds for every Poisson intensity or finite binomial slab, and is not the unrestricted formal proof of Conjecture IV.2.
