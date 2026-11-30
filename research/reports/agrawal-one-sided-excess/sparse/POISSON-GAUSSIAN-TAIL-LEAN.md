# Signed Poisson Gaussian integrals and tail components

Lean verifies the signed-root substitution and the Gaussian integrals for the analytical shortcut. For residual rate 0 < a ≤ 1, intensity q > 0 and C = 1/sqrt(a) − 1:

- `AgrawalPoissonDensity.poissonExcess_right_integral` bounds the physical excess density integrated on [q,b] by C/2 for every b ≥ q.
- `AgrawalPoissonDensity.poissonExcess_left_integral` bounds the analogous integral on [l,q] by 3C/4 for q/6 ≤ l ≤ q.
- `AgrawalPoissonTail.mode_one_over_sqrt`, `inv_sqrt_lattice_le` and `tail_scalar` verify the Stirling envelope, the exact finite inverse-square-root sum bound and the scalar tail envelope 26 exp(−480a) for q ≥ 900 and a ≥ 1/169. The tail envelope uses the tangent inequality to sqrt at q=900.

Reproduce with `bash verify-poisson-gaussian-tail.sh lake env lean -j1 --stdin` from a configured Mathlib project. The source stream is 21,357 bytes, SHA-256 `cdf36e42894ecdca2e02c574ea417f485fd2a325c3692e47f71d0ae06907451d`. Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` exited 0, and every listed theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

The clipped Poisson lattice sums are not yet connected to these pieces. The finite binomial census and unrestricted Agrawal IV.2 theorem still need Lean verification.
