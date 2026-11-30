# Kernel-checked compact angular bound

`ExactPoly.angularQuarticIntegral_compact` checks the actual integral bound on 0 ≤ u < 5. It replaces the earlier directed quadrature and the external Bernstein comparisons with a Lean certificate.

The signed Taylor remainder is proved by differentiating consecutive truncations. Their quartic moments are obtained by integrating integer polynomial coefficients. A common positive denominator is verified to be divisible by every term denominator. For the five residual polynomials, an integer homogeneous substitution maps each half-open interval to z ≥ 0. Each resulting power coefficient is nonnegative, checked with `decide +kernel`. This is equivalent to positivity in the nonnormalized Bernstein basis; it checks the full real intervals rather than sampling.

Replay: `bash VerifyAngularBernstein.sh lake env lean --stdin` with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Stitched SHA-256 `cb904917745ce4e920aca2c7eb678c154d0e16ded5cd951ca966f1a9cdf91814`. The printed theorems use only the standard axioms. The comparison with the original angular kernel and the u ≥ 5 tail still need to be assembled; the separate joint endpoint comparison is not verified here.
