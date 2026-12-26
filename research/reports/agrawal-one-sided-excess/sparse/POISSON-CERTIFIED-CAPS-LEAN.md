# Lean verifies both analytical Poisson caps

For each of the 17 exact residual-rate/allowance pairs and every finite cutoff N, Lean verifies both direct Poisson-mass bounds:

- `AgrawalPoissonCore.certified_upper`: sum over 0 ≤ k ≤ N with k > q, for every real q ≥ 1.
- `AgrawalPoissonCore.certified_lower`: sum over 0 ≤ k ≤ N with k < q, for every real q ≥ 900.

The weight is the Poisson self-mode mass times `exp(-a D)-exp(-D)`. The lower-tail proof includes the k=0 atom. The proof joins the lattice correction, signed-root Gaussian integrals and exact rational comparison to the prescribed allowances. No adaptive table is used in either theorem. See [POISSON-ANALYTIC-CAPS.md](POISSON-ANALYTIC-CAPS.md) for the written argument and exact cell count.

Reproduce with `bash verify-poisson-certified-caps.sh lake env lean -j1 --stdin` from a configured Mathlib project. The assembled source is 58,678 bytes, SHA-256 `4bd07e0c655442addca04387d7c0298dcf0c95d3f2408e32c88110919badd0f2`. Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` exited 0. Both listed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The two theorems use the standalone signed-mass definitions. They are not yet wired into the binomial transfer's existing signed Poisson interface. The lower sign below intensity 900 still uses the separate finite cells, only the first 32 of which have a continuous Lean receipt. The finite binomial census and the unrestricted conjecture are not Lean-verified.
