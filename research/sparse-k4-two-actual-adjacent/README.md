# Adjacent-actual subdivided K4: exact signed subquadratic counting

[Written algorithm and proof](proof.md). This pattern keeps two adjacent edges of K4 and subdivides its other four edges once each. On an arbitrary loopless m-edge support, the labelled signed weighted homomorphism count costs O(m^(1.999+epsilon)); the injective count is strictly subquadratic via the verified exact quotient catalogue. No assumption of bounded host degeneracy, shared weights, or nonnegative weights. This is one exact pattern, not a K5 result or experimental wall-time comparison.

Replay with Node and the [pinned catalogue](https://github.com/derekblair/math-proofs/blob/48f479b4797bcf2ecfb1ea0269725f4029f2dd5d/research/sparse-ten-edge-frontier/P11-INV.log):

```sh
set -o pipefail
sha256sum -c SOURCE.sha256
printf '50aa88375cfb411e3331b0f599e11875a965d6ee31abbd090c98351db2a08931  P11-INV.log\n' | sha256sum -c -
(node budget.js && node fixed-rectangles.js && node control.js && node closure.js P11-INV.log) | diff -u REPLAY.log -
```

The exact check covers 417,186 degree boxes without gaps, 2,240 literal signed comparisons, and the homomorphism and injective census transitions. It does not formally prove matrix-multiplication bounds, measure practical speed, or claim historical priority for this result.
