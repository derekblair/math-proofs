# Explicit full exact-order near-dyadic tail from 2^12

The [proof](proof.md) gives $g(3\cdot2^a)<g(2^{a+2})$ for every integer $a\ge4,096$. The new ingredient is a rank-restricted use of the BNV presentation bound, freeing the low-rank accounting for a uniform receiver threshold. It improves the [2^15 cutoff](../erdos1160-explicit-full-tail-2pow15/README.md) eightfold and the [2^20 cutoff](../erdos1160-explicit-full-tail-2pow20/README.md) 256-fold. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already establishes eventual comparison. This is an explicit numerical refinement, not a result for the remaining interval or the cumulative or general conjecture, and not Lean verification.

Run `sh run-cold-check.sh` with Python 3 to authenticate the preceding proof and repeat the exact rational comparisons. The replay does not prove the inherited structural group lemmas.
