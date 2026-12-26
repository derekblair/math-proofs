# Explicit full exact-order near-dyadic tail from 2^18

The [proof](proof.md) gives $g(3\cdot2^a)<g(2^{a+2})$ for every integer $a\ge262,144$ with the already checked structural dependencies. It lowers the [preceding explicit 2^20 bound](../erdos1160-explicit-full-tail-2pow20/README.md) fourfold using sharper presentation and rank-receiver estimates. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already proves eventual comparison, so this is an explicit numerical cutoff, not the first eventual theorem. It does not settle the middle finite interval, cumulative or full Erdős #1160, or provide Lean verification.

Run `sh run-cold-check.sh` with Python 3 to authenticate the preceding proof and replay the exact rational audit. This does not reprove the inherited structural group lemmas or enumerate groups.
