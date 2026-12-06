# Agrawal IV.2 in the high-variance regime

## Improved cutoff: standard deviation at least 128

Lean now verifies the same finite, one-sided inequality below when
sqrt(n p (1-p)) ≥ 128, using the Chernoff tail on the signed half
rather than paying for both tails beyond the Gaussian window.
Seven explicit rational boxes in sqrt(1-x) verify the remaining
normalized budget. The anchor x=1/8 is checked separately.
As before, the separately verified near-one theorem covers x≥168/169.
This does not prove the low-variance regime.

```sh
lake env bash /path/to/high-variance/verify-128.sh lean -j1 --stdin
```

The checked input was 347220 bytes, SHA-256 `abd03ce2c43d78e77ac90ab1050bfda5274449f07d740d286aad145e42faf585`.
Exit zero; only propext, Classical.choice and Quot.sound for
`AgrawalIV1.agrawal_IV2_normal_through_168_169`.
The same input verifies `finite_signed_curvature_chord`, an exact
endpoint interpolation inequality for a fixed signed count set.
It requires explicit endpoint, tilted moment and untilted score bounds;
no low-variance census is claimed.

## Earlier cutoff: standard deviation at least 512

For every positive integer n, real probability 0 < p < 1, and tilt
0 ≤ x ≤ 168/169, if sqrt(n p (1-p)) ≥ 512, the literal finite
one-sided binomial KL moment is at most (1-x)^(-1/2). The term uses
exp(x n D(k/n || p)) for k > np and 1 otherwise. Equality k = np
has zero deviance. The proof uses reflection for p > 1/2.
The separate [near-one theorem](https://github.com/derekblair/math-proofs/blob/302cf0a550be6cb50094702cbe3c936541517761/research/reports/binomial-angular-kl-half-power/BinomialReflection.lean)
checks the overlapping range 168/169 ≤ x < 1 without a variance
assumption. The two checked results cover every tilt in the high-variance
regime; the combined theorem is not part of this replay.
The remaining low-variance cases of the full conjecture are open in this
draft. There is no priority claim or uniform 2/e claim.

The new proof separates both half-lattice Gaussian sums, includes the
shifted-grid midpoint error, and uses the untilted complement rather than
bounding both halves by the larger tilt. A chord from 0 to 1/8 covers small
tilts. The support fragments are self-contained copies of the analytic
dependencies (including prior IV.1 lemmas and the exact midpoint/reflection
bounds), so this replay does not depend on unmerged PRs.

Replay with Lean 4.34.1 and Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. From a configured
Mathlib checkout, pass the Lean command:

```sh
lake env bash /path/to/high-variance/verify.sh lean -j1 --stdin
```

The verified source stream is 333351 bytes, SHA-256
`80a03fa130a2094a9cd48978b3971b054182fffdd7602e84542f9568e1fb71be`.
Replay exited zero. Lean printed only propext, Classical.choice and
Quot.sound for `AgrawalIV1.agrawal_IV2_normal_through_168_169`.

Two supporting lemmas for the remaining low-variance regime also replay:
`composed_signedExcess_second_lower` bounds the signed summand curvature,
and `signed_excess_untilted_curvature` bounds the untilted squared-score
sum by the exact binomial Fisher information in the intensity parameter.
These do not certify a finite low-variance cover.
