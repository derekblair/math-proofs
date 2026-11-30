# Bernoulli KL curvature in the normal window

`NormalCurvature.lean` proves the local deviance bounds used by [the high-variance argument](MIDDLE-COMPACTIFICATION.md). The exact Bernoulli KL formula is the same as in the base tilt theorem. The proof differentiates it twice, yielding the reciprocal Bernoulli variance on `0 < u < 1`. Applying the derivative monotonicity criterion twice proves the lower quadratic bound on any interval where the Bernoulli variance has a uniform upper bound. This avoids integrating a singular derivative at 0 or 1.

For `0 < p ≤ 1/2`, let `v = p(1-p)`. For `0 ≤ r ≤ 1/3` the checked bounds are:

* `normalKL_window_left`: `D(p-vr || p) ≥ (vr)^2/(2v)`.
* `normalKL_window_right`: `D(p+vr || p) ≥ (vr)^2/[2v(1+r)]`.
* `normalVar_window_left` and `normalVar_window_right`: the corresponding Bernoulli variances are at least `v(1-r)` and `v(1-r^2/4)`. These are the lower bounds needed in the denominators of the Stirling prefactors.

Replay: `lake env lean NormalCurvature.lean` with Lean 4.34.1 and Mathlib pin `d13f23b723b8a846827a245b89c10fc7d3f11612`. SHA-256 `820162548b09e729bc0d20e2ecf1e7d64098a0a0d8e10a8210c95b3d93d05cde`. All printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The checked scalar budgets are in [NORMAL-BUDGET-LEAN.md](NORMAL-BUDGET-LEAN.md). The tilted mass comparison, the lattice summation, and the full assembly are not certified by this file.
