# Lean verification of the binomial mean and small-tilt reduction

`binomial_mean_KL_le` proves that the literal mean of the binomial KL deviance is at most 87/100 for every n≥1 and 0<p<1. It connects the repeated-Bernoulli operator to the exact binomial count mass using Pascal's recurrence, computes the binomial variance, bounds the negative cubics by the verified Poisson comparison, and recombines the two entropy terms by reflection.

`agrawal_IV1_small_from_midpoint` proves the small-tilt range 0≤x≤1/8 at every interior p, provided the conjectured bound at x=1/4 is available for that n and p. No other mean, comparison, or probability assumptions remain. The midpoint anchor is already checked at high variance, so `agrawal_IV1_normal_through_five_sixths` gives an **unconditional** two-sided theorem for sqrt(n p (1−p))≥20 throughout 0≤x≤5/6. Finally, `agrawal_IV1_deterministic` checks p=0 and p=1 for every 0≤x<1.

Replay: `bash VerifySmallBinomial.sh lake env lean --stdin` with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Stitched SHA-256 `5e7f8e951c5d96cee93d6dda969bbe5d3a69115efbc89cdf9219a7ba30e029f7`. The printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The sparse middle guards and the sharper large-tilt branch still need full kernel verification. No full-conjecture or priority claim.
