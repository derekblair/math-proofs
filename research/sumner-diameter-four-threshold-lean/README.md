# Exact universal threshold at diameter at most four

Stage both modules in `lean/Mathproofs/Combinatorics/` over PR #271's exact
green upper-bound head ec996c470373a2ff140fedb7ce15d73a0e865603. Add both imports
to the usual umbrella or build explicitly, from `lean/`:

    lake build Mathproofs.Combinatorics.TournamentDiameterFourSharpness
    lake build Mathproofs.Combinatorics.TournamentDiameterFourThreshold
    lake env lean Mathproofs/Combinatorics/TournamentDiameterFourSharpness.lean
    lake env lean Mathproofs/Combinatorics/TournamentDiameterFourThreshold.lean

Require seven public axiom audit lines with only the repository's standard
axioms. Not compiled here. No remote changes.

Sharpness.lean independently builds the cyclic tournament and gives its exact
out-neighbor cardinality by a forward-offset bijection. It constructs the
actual finite outward star on any original label set and proves it a genuine
tree of diameter ≤2. Its obstruction at exactly 2n−3 concerns every injective
arc-preserving embedding, including n=2. Threshold.lean is the short
umbrella theorem on Fin n and Fin m; it inherits upper original-label
theorem and restricts the explicit obstruction to any smaller host order.
