# Verified cached Poisson-to-binomial cover interface

Lean has verified the adjoining cover of all 1,847 intensity intervals on [1/64, 32768]. Conditional on the cached integer box checks, `AgrawalIV1.signed_binomial_large_from_cached_cover` proves the signed binomial node bounds for n ≥ 655360 and the stated positive-intensity range. It includes the quantitative overhead of Poisson transfer and the tail. The adjacent-rate interpolation is independently checked in `SignedBinomialRateMesh.lean`.

The prepared-row variant lets one exact verification of the raw Poisson deviance rows serve all 17 rates. `signedCachedBoxCheck_of_prepared` requires a Lean equality to the deterministic row constructor and an integer-sum check. It does not take outside preprocessing as an assumption about real-valued functions. The full numerical census has not been run through this variant yet.

Replay with `bash verify-poisson-prepared-cover.sh lean -j1 --stdin` in the pinned Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` environment. The concatenated source is 547,537 bytes, SHA-256 `2e23c6904d1499fd2023c3cdd96e43ff798aa34040faad12611235e35f104284`, verified exit 0. The interval partition has no axioms. The conditional binomial theorem has only `propext`, `Classical.choice`, and `Quot.sound`. The prepared-row bridge has only `propext` and `Quot.sound`.

This is not Lean verification of the entire conjecture. Intensity-row equalities and all rate sums in the terminal census, and the lower sample-size binomial census, remain unverified in Lean.
