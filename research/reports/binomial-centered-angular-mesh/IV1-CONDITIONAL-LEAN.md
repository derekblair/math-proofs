# Exactly one finite premise remains in the Lean assembly of IV.1

The theorem `BinomialAngularKL.agrawal_IV1_of_finite_sparse` in
[`IV1ConditionalLean.lean`](IV1ConditionalLean.lean)
binds the actual verified large-tilt, high-variance, small-tilt and
large-sample sparse proofs. The only unproved hypothesis is
`IV1FiniteSparse`, the original moment bound on
(1\le n<5600), (0<p\le1/2), (np(1-p)\le400),
(a=1-x\in[1/6,7/8]). This is a theorem implication, not an axiom.
The final proof uses the literal binomial moment and endpoint probabilities.

    bash VerifyIV1Conditional.sh /path/to/math-proofs lean -j1 --stdin

The checkout must contain the pinned commits used by the large-tilt
replay. Lean 4.34.1 / mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` checked the exact
641,183-byte input with SHA-256
`c334f7d351f704a1d75d929079dc9836a274b02d77759e84da5a5839b966448c`.
The terminal theorem depends only on `propext`, `Classical.choice`,
and `Quot.sound`. No (nge5600) cases, high tilts or reflection cases
are left as assumptions.

The exact external circuit proof for the finite premise is available
separately. Its complete Lean replay is still pending. This is not a
claim that all of IV.1 is fully Lean-verified.
