# Literal permutation indices and signed partition pushforward

Two ordinary Lean pieces cross-check certificate interfaces.
LiteralPermutations proves the actual five-mark loop enumerates
120 arrays and every mathematical permutation has a literal
index in that loop, with no dependence on hashes. This does not
yet identify the raw optimized per-word move or cut data at an
index. WeightDominance proves that signed partition weights
push through composing arbitrary finite merges and that a
compatible coarser state preserves a witnessed zero defect when
the later recurrence is pushed forward. This is the algebra
behind the adjacent weighted partition code, not a verification
of the concrete Python search or a universal flow theorem.

Replay with Lean 4.27.0 and the pinned Mathlib directories on
LEAN_PATH, plus adjacent source packets.
