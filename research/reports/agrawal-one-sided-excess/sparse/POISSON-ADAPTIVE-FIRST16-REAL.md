# Continuous adaptive Poisson proof for the first 16 boxes

Lean verifies both directed truncated Poisson sums over counts 0 through 32,768, at all 17 prescribed rational residual rates, for **every real intensity** in [16/1024, 1722/1024]. It uses 1,211 checked prepared rows and 544 directed caps. The 16 cells share endpoints and cover the interval without gaps. The generic `AgrawalIV1.signedPoissonAdaptiveBoxBounds` turns valid prepared rows and caps into real inequalities; the final theorem is `AgrawalIV1.signedPoissonAdaptiveFirst16`.

## Reproduction

From the pinned project's Lean environment run:

```sh
bash research/reports/agrawal-one-sided-excess/sparse/verify-poisson-adaptive-first16-real.sh lake env lean -j1 --stdin
```

The assembled source is 774,786 bytes, SHA-256 `492692d3736da8e97517ca19f8b022f429a2dd65c56b44fab26af2e2f88da819`. A replay on November 30, 2026 with Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and one Lean worker exited 0. Both named theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

This verifies the continuous Poisson side on these cells, not all 1,071 adaptive cells or the separate finite binomial census. The unrestricted Lean proof of Agrawal IV.2 is not complete. See [FULL-IV2.md](FULL-IV2.md) for the separate complete written computer-assisted proof.
