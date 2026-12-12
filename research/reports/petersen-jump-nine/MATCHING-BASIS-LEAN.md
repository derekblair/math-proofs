# Lean verification of the matching-connectivity factorization

`MatchingBasis.lean` verifies the recursive basis of [Cygan–Kratsch–Nederlof](https://arxiv.org/pdf/1211.1506), Definition 3.1 and Theorem 3.4. It includes the bit-complement evaluation matrix, executable projected-coordinate correctness, and the unconditional factorization. `LocalMatching.universalLocalSplit` discharges the previous remaining premise using arbitrary-label common-pair removal and the four- and six-port identities. Its finite-label interface `LocalMatching.cknXorLabelledReplacement` turns exact coordinate XOR equality and connectivity with an arbitrary exterior into an explicit connected numerical replacement.

Reproduce with `lean MatchingBasis.lean` in Lean 4.34.1. Exit 0; the final three named declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The local finite tables use kernel evaluation, not `native_decide`. The result formalizes a published theorem; no mathematical priority is claimed.

Remaining: apply this interface to the concrete jump-nine strip data, and connect with the actual generalized Petersen Mathlib Hamilton-walk theorem. The written computer-assisted classification and independently replayed certificate remain separate from the unfinished end-to-end Lean result.
