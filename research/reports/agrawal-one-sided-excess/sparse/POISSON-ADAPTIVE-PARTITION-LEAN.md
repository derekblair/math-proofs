# Lean-checked adaptive Poisson count partition

The adaptive row constructor accepts an arbitrary radius multiplier and divisor. Lean proves that for every such choice and for any mode function, the generated blocks are adjoining, cover exactly the requested count range, and use the mode value evaluated at each retained left endpoint. This separates the sound geometry from the external choice of a more efficient grouping.

For the first adaptive intensity interval, [16/1024, 32/1024], the new parameters (1,8) produce exactly 75 rows; Lean checks this count without axioms. The old fixed parameters (2,48) used 344 rows on the same interval. The reduction is a statement about rows, not a complete-kernel timing measurement.

Run `lake env lean PoissonAdaptivePartition.lean` using Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The exact 2,282-byte source exited 0 (SHA-256 `1b87228a3c96b912a9ccc24657741272c026d7769cb588c2f9ac402d5dc7c586`). The generic partition and mode results use only `propext` and `Quot.sound`.

The adaptive numerical inequalities have been replayed externally. This file proves the row geometry; it does not yet verify the new sums in Lean or close the full conjecture.
