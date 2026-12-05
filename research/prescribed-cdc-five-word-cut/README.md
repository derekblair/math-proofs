# Exact word rows and conservative cut envelopes for the five-mark checker

This packet connects the literal checker’s four UInt64 masks to their 256
Boolean membership bits, including extraction and insertion of a UInt16 row,
OR, intersection, and the empty mask. A simple reference row convolution
then computes the exact XOR support on those same word rows and proves
the literal tau-closure of the word-row result. The membership
lemmas and reference convolution are ordinary Lean; the latter is conditional
on the table audit.

In the literal certificate both low tables in the actual checker are
exhaustively audited: all 65,536 population counts and 16 × 65,536 × 16
translated membership bits. These two literal checks use Lean's
`native_decide` and the disclosed compiler trust. The table checks are not
an audit of the optimized full-convolution routine.

Separately, ordinary Lean proves that the checker’s indexed list of 18 cut
pairs reflects conservative cut envelopes, that its `bounds` test preserves
the envelope at a fork, and that a mathematically robust root passes its
terminal `robust` test when its signature is justified. The literal
leaf-signature lemma uses kernel evaluation, not native evaluation.

Replay with Lean 4.27.0 with the pinned Mathlib on `LEAN_PATH` and the published sibling directories:
`LEAN_BIN=lean LEANC_BIN=leanc bash replay.sh`. This packet does not yet
prove the equivalence of the early-exit optimized convolution, the support
permutation tables, or the full packed-to-abstract catalogue induction.
