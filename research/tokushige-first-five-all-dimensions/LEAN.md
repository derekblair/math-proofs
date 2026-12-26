# Lean certificate for the fifth-histogram lifting step

`OnlineLift.lean` proves that for every centered fifth histogram summing to one in the allowed interval, and every arbitrary three- or six-coordinate block histogram, a cyclic shift of the latter preserves the allowed interval after reinsertion. The file connects this centered statement to actual counts, proves invariance of the earlier exact balances, and constructs an admissible path for every finite list of removed blocks.

Replay with Lean 4.34.1: `lean OnlineLift.lean`. It uses only `Std` and reports the standard axiom dependencies (`propext`, `Classical.choice`, and `Quot.sound`); no unproved lemma is assumed.

This verifies the lifting step only. The first-four balanced-deletion/residual-size lemma and the residual word-counting existence proof are not verified by this file.
