# Explicit terminal bounds for the IV.1 replay

The first end-to-end Lean replay reached the slab from n=1714 through n=1999. The individual integer route checks and their balanced joins passed, but the final existential assembly could not elaborate the square-root based terminal index by definitional reduction.

The emitter now proves the index equality separately with `decide +kernel` in each of the eight square-root slabs. All eight closed index equalities passed in Lean 4.34.1 independently without axioms. The change does not alter intervals, routes, tolerances, or the mathematical statement.

A complete replay of the corrected source is required before marking IV.1 as fully Lean-verified. The earlier written proof and independent exact external replay are unchanged.
