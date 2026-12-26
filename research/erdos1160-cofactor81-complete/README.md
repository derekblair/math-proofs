# Complete cofactor 81 comparison

For every integer a ≥ 0, the exact number of isomorphism classes of groups of order 81·2^a is strictly less than at order 2^(a+7). The proof exhausts the normal odd Sylow, moving monomial and Heisenberg, moving block, and centralizing odd-core cases. The four source families charge one common rankwise target count rather than assuming disjoint reserves.

This closes the only fourth-power cofactor excluded by the [prime-at-least-five packet](../erdos1160-prime-fourths-ge5/). Together with the earlier packets, every odd prime power cofactor up to the fourth power is covered, at every exponent a. [Li–Qiao v3](https://arxiv.org/abs/2610.14509v3) give a broader eventual comparison; the result here is explicit and covers all exponents. Neither the full Erdős problem nor Lean verification of the counting argument is claimed.

Run `sh replay.sh` for the new centralizing branch, its 379 finite rows (worst margin 3 bits) and the shared-pool rational guards. Run `sh replay-all.sh` to check the three companion packets before the new branch. This is exact integer/rational verification of the bounds, not end-to-end Lean.
