# Continuous adaptive Poisson proof for the first 32 boxes

The first 32 continuous intensity cells cover [16/1024, 5270/1024] with no gaps. Both directed truncated Poisson sums, over counts 0 through 32,768, pass at all 17 prescribed residual rates on that entire real interval. The last 16 cells add 1,260 prepared rows and 544 directed comparisons. The joined theorem is `AgrawalIV1.signedPoissonAdaptiveFirst32`.

From the configured project, run:

```sh
bash research/reports/agrawal-one-sided-excess/sparse/verify-poisson-adaptive-first32-real.sh lake env lean -j1 --stdin
```

The exact input is 942,712 bytes, SHA-256 `73588feae31929f5481c21e2c32730130c58a4240713d2ccbf76aedd135bc67e`. Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` exited 0; the joined theorem and `AgrawalIV1.signedPoissonAdaptiveNext16` use only `propext`, `Classical.choice`, and `Quot.sound`.

The remaining cells and finite binomial census are not checked by this replay. See [the separate analytical route](POISSON-ANALYTIC-CAPS.md) for a written replacement of most of the remaining Poisson cell obligations. That replacement is not Lean-verified.
