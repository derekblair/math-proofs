# Lean checkpoint for the final grid-phase cohort

`GridPhasePartial.lean` was accepted by Lean 4.34.1 with `lean --stdin < GridPhasePartial.lean`. It checks the 486 short-position/phase combinations, proves a generic finite weighted union bound, checks the numerical slack from the recorded tail maximum list, and proves the rank-band conclusion assuming the stated physical counts and valid tail upper bounds for the pool. The key declarations are `prefix_kernel`, `weighted_union_bridge`, and `conditional_final_grid`; the reported axioms are standard only.

This is **not** Lean verification of the complete dimension-34 proof. The actual word-to-histogram normalization, the 5,526,360 distribution checks that give the numeric tail bounds, and the preceding atlas still require a formal bridge or a verified checker. The independent C++ proofs and replay remain the source of those exact enumerative claims.
