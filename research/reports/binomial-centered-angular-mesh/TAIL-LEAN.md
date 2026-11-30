# Lean-verified Chernoff and sparse block bounds

On Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612,
run from this directory with the pinned Mathlib environment active:

    bash VerifyTail.sh lean -j1 --stdin

The stitched source SHA256 is
`01e1d30eec86308c0644454a4c135a27ecf899af76f8246426095a1c0c87e279`.
The previous literal tilt proof stays in its existing file.
The new theorems use only propext, Classical.choice, and Quot.sound.

- `binomial_deviance_tail` verifies the two-sided Chernoff bound at every
  real threshold, including the binomial endpoint counts. It compares
  likelihoods at the least count in the upper event, then complements
  the lower count event.
- `finite_tilt_tail_le` verifies the arbitrary finite tilted tail bound
  by telescoping over observation levels, so no integration lemma or
  measure representation is required.
- `binomial_sparse_index_tail` verifies the discarded k≥1600 part is
  below 2^−64 in the sparse middle region, without an unproved
  Chernoff or numeric premise.
- `binomial_middle_le_block` bounds the full, literal binomial moment
  by the clamped finite-block expression plus the stated exact tail.
  It is the formal analytic reduction for a single census box.

The directed numerical enclosures, aggregate box coverage, and other
parameter regimes are not yet kernel-checked. This is not an
end-to-end Lean proof of Conjecture IV.1.
