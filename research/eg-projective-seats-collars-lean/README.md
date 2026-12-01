# Kernel-verified local seat and collar lemmas

Lean 4.34.1 verifies the finite six- and seven-seat link facts and
collar checks used in the projective small-face-excess arguments.
Use `lean --stdin < SeatsAndCollars.lean`. The finite corollaries
use ordinary kernel `decide` and arithmetic proofs; no native
evaluator or new axiom is used. The compiler and axiom audit are in
`VERIFY.log` (machine label removed).

This is a partial formalization. The dual description, topological
cover, projection and neighborhood/defect arguments remain written.
It neither establishes the entire projective theorem in Lean nor
resolves unrestricted Erdős–Gyárfás.
