# Kernel-verified tournament capacity lemmas

Reproduce with Lean 4.34.1: `lean --stdin < Capacity.lean`. Only Lean core is required. The actual compiler and axiom-audit output is in [VERIFY.log](VERIFY.log) (machine label removed).

The Lean source proves the score sum directly from tournament matrix axioms, a score-cap cardinality bound, the deficit bound on low vertices, and at least 22 safe predecessors in the precise order-28 repair range. It also verifies independent torso capacity arithmetic.

These are components of the written graph theory, not a formal proof of the complete embedding theorem, or a resolution of the unrestricted Sumner problem. The axiom audit lists only standard Lean axioms and no `sorryAx`.
