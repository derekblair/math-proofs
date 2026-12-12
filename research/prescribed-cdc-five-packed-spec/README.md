# Ordinary Lean specification of the literal packed palette

The actual flows on an arbitrary-depth binary branch use
two coordinates over ZMod 2. Lean shows that the sum of all five
loads is the stem color, so the first four positions in each
coordinate determine the full result. This gives exactly 256
possible points for a fixed stem.

`FivePaletteSemantics.lean` proves that the actual normalized
fork operation is the union of its two palette rotations and
that a common profile point is equivalent to a normalized
zero-demand join. `FiveBitCodec.lean` gives an inverse eight-bit
codec and proves its XOR and three rotation equations.
`ReferencePackedFork.lean` then proves these equations against
the actual index functions `left`, `right`, and `tau` of the
literal closure verifier and proves each packed leaf seed.

The axiom audit uses only standard Lean axioms. This covers the
mathematical packed representation and scalar transforms, not
yet the optimized multiword row scan/lookup, the soundness of
the full finite checker, or its final connection to the abstract
solver. Run `./replay.sh` with the same pinned Lean and Mathlib
environment used in the original five-mark packet.
