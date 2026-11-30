# Checked normal-regime corrections and outside-window threshold

The normal-regime error budget in [MIDDLE-COMPACTIFICATION.md](MIDDLE-COMPACTIFICATION.md) has three lattice corrections. `normalCorrection_lattice` verifies their aggregate bound on an arbitrary finite shifted grid: after multiplying by the spacing h and sqrt(b), the three sums contribute at most (26/9)/sqrt(b) + (13/6) h. It includes the reflection of the left correction. The proof checks each mode, the three peak constants, and the first and third moment integral bounds by elementary primitives; no improper integral or external arithmetic is required.

`normalKL_outside_window` verifies that if 0 < p ≤ 1/2 and a proportion u in [0,1] lies at least p(1−p)/3 from p, then its KL deviance is at least p(1−p)/24. The proof uses monotonicity on the two closed halves and includes u = 0 and u = 1.

Replay with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
bash VerifyNormalCorrections.sh corrections lake env lean --stdin
bash VerifyNormalCorrections.sh outside lake env lean --stdin
```

The checked stitched SHA-256 digests are `f5a67c5a6092025ae06ee76979a151479e7dfc53a9406af0dfb0c8a97e252d62` and `1f2fa8a687f4ec2808269b7bba4faeef96721b2c43cb38485c73829e10f76cbd`, respectively. All printed results use only standard axioms. The high-variance MGF theorem still needs the formal assembly connecting the exact binomial sum to the lattice bounds and Chernoff tail.
