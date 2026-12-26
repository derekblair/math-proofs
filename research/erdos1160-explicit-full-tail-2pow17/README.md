# Explicit full exact-order near-dyadic tail from 2^17

The [proof](proof.md) gives $g(3\cdot2^a)<g(2^{a+2})$ for every integer $a\ge131,072$ with the preceding pin. This halves the [2^18 endpoint](../erdos1160-explicit-full-tail-2pow18/README.md) and is eightfold smaller than the earlier 2^20 endpoint. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already proves eventual comparison. This is an explicit numerical cutoff, not a first eventual theorem or a proof of the finite gap, cumulative problem, full Erdős #1160 or Lean result.

Run `sh run-cold-check.sh` with Python 3 to authenticate the preceding proof and replay the exact rational control. It does not reprove the structural group lemmas.
