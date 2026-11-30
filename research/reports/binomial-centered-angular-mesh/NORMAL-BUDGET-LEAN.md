# Kernel-checked normal-regime scalar budgets

`NormalBudget.lean` proves the two scalar comparisons at the end of the normal-regime argument in [MIDDLE-COMPACTIFICATION.md](MIDDLE-COMPACTIFICATION.md). The domain covers every **real** standard deviation at or above the stated threshold, not just a finite sample of standard deviations.

* `normal_budget_two_sided`: σ ≥ 20 and 1/6 ≤ a ≤ 7/8.
* `normal_budget_one_sided`: σ ≥ 65 and 1/37 ≤ a ≤ 7/8.

Fourteen closed rational intervals cover the two rate ranges. On each interval the lower and upper square-root bounds are checked by squaring; monotonicity replaces σ by its threshold and the exponential argument by its smallest positive value. The exponential comparison follows from exp(z/32) ≥ 1 + z/32, raised to the 32nd power and reciprocated. All endpoint arithmetic is checked by `norm_num`, with no external numeric oracle or `native_decide`.

Replay with Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`: `lake env lean NormalBudget.lean`. The verified SHA-256 is `9ca51a907ffc6cfe9e18bc9ef9ac8929de6c9fd0b85285e9355592f5489c056b`; each theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

The file checks the scalar error budget, not the Gaussian lattice-sum or local summand bounds that produce that budget. Thus neither the high-variance MGF theorem nor the full conjecture follows in Lean yet.
