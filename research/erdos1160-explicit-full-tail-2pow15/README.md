# Explicit full exact-order near-dyadic tail from 2^15

The [proof](proof.md) gives $g(3\cdot2^a)<g(2^{a+2})$ for all integers $a\ge32,768$, using sharpened Gaussian presentation bounds and exact rank bands. It improves the [2^17 cutoff](../erdos1160-explicit-full-tail-2pow17/README.md) fourfold and the [2^20 cutoff](../erdos1160-explicit-full-tail-2pow20/README.md) 32-fold. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already proves eventual comparison; this is an explicit bound, not the first eventual proof. The finite gap remains and there is no cumulative, full Erdős #1160, or Lean result.

Run `sh run-cold-check.sh` with Python 3 for exact rational replay and prior-proof authentication. This does not enumerate groups or re-prove the inherited structural lemmas.
