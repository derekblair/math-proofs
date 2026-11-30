# Lean-verified finite-block inequalities

[FiniteBlockLean.lean](FiniteBlockLean.lean) verifies the analytic
finite-block envelope that underlies the middle-region C++ checker in
[FULL-IV1.md](FULL-IV1.md). Run `lean FiniteBlockLean.lean` in the
project's pinned Mathlib environment. Verified with Lean 4.34.1 and
Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612.
The checked file SHA256 is
`51527894bf7e5676a6bc0713b7bbd15a16ba66316852b7ca9a0cf7f43279e158`.

- `countKL_eq_bernKL_formula` identifies the exact Bernoulli
  divergence in count coordinates.
- `countKL_antitone_size` proves that the deviance decreases as
  sample size grows at fixed fitted intensity and count. It uses
  convexity of u log u, which handles observed count zero.
- `countKL_clamp_min` proves the intensity box's exact minimum is
  achieved by clamping the observed count to the box. It handles an
  interval starting at zero without taking an undefined logarithm.
- `sparse_intensity_caps` proves the two variance-based intensity
  caps, in addition to the input condition l ≤ n/2.
- `selfMode_antitone` proves the sample-size monotonicity of the
  self-mode binomial mass at fixed observed count. The proof uses the
  consecutive-binomial-coefficient identity and log concavity.
- `finite_head_le_block` combines these results to bound the full
  truncated sum of real tilted terms for all real points in a box.

The replay reports only the standard axioms propext, Classical.choice,
and Quot.sound for these theorems. The finite box coverage, directed
log and exp tables, tail bounds, and the small-/large-parameter
results still need Lean integration. This file is not an end-to-end
Lean proof of Conjecture IV.1.
