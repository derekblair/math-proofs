# Lean signed grid for Poisson excess

Run `bash verify-poisson-grid.sh lean -j1 --stdin`. The 403382-byte input with SHA-256 `edd8c650c2bcb6a11082aff3c13711f1a823cc66cc8d5aa0b631d25409af45ae` exited 0 using Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Lean checks both exponential directions at the actual fixed-point precision, directed grid indices, saturation, the factorized signed weight, and both upward products used for each count block. `AgrawalIV1.signedGridBlock_sound` and the clipped lower-exponential bounds use only standard axioms. Three integer regression identities were evaluated by `decide +kernel` and use only propext. The alternative binary lower lattice (logarithmic recursion depth) is verified but has not replaced the directed recurrence in the external cover.

This verifies the arithmetic interface, not the finite or Poisson numerical tables or the unrestricted IV.2 theorem.
