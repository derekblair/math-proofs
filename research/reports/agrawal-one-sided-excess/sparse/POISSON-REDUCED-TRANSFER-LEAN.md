# Reduced Poisson transfer and first fully checked box

Lean verifies the transfer with count cutoff 32,768 and intensity at most 16,816. The finite transfer factor is at most 35/32. The omitted tilted tail is at most 2^-19: beyond the cut the Poisson deviance is at least k/7, and the signed Chernoff tail applies. With a Poisson node allowance of (9/10)T, the head is at most (63/64)T, and the tail fits in the remaining budget for T ≥ 1/16.

Run `bash verify-poisson-reduced-transfer.sh lean -j1 --stdin` in the pinned Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` environment. The replay exited 0, checking 5e58563af5c2c18b239b509d8ea85fe26d8b8f04faf48df8339b88d5e1baec5d (395,368 bytes); the conditional theorem `AgrawalIV1.signed_binomial_large_from_poisson_cut32768` uses only `propext`, `Classical.choice`, and `Quot.sound`.

The standalone `PoissonReducedFirstBox.lean` verifies all 344 prepared rows against the deterministic constructor and checks both exact sums at each of the 17 rates for the first actual adaptive interval, [16/1024, 32/1024]. It verifies every finite index of all four balanced cache trees, 770 lookup equalities total. In one same-input kernel comparison, checking the first rate took 1.07 s with the trees versus 3.07 s with indexed arrays. That is one benchmark, not a whole-census speed measurement. Replay with `lake env lean PoissonReducedFirstBox.lean`; source SHA-256 `95a61748059576d9b38c1eb905428b80cf9331b875431c2fbc18d402a8479b98` (75,818 bytes, exit 0).

The full numerical Poisson cover still needs kernel verification. Only the first reduced box and the analytic transfer are certified here. The finite binomial census and full Conjecture IV.2 remain unverified in Lean.
