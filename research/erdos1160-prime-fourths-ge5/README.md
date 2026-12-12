# Fourth powers of odd primes at least 5

For all primes q ≥ 5 and integers a ≥ 0, the number of isomorphism classes of groups of order q⁴·2^a is strictly smaller than at the next power of two. The target shifts are +10 for q=5, +12 for q=7 and +14 uniformly for q≥11, with C₂ cancellation supplying the larger shifts. The argument does not cover q=3 (cofactor 81) or the full Erdős #1160 problem. The previously published [Li–Qiao eventual theorem](https://arxiv.org/abs/2610.14509v3) is broader for sufficiently large orders; the contribution here is an explicit all-exponent comparison in this family.

The new structural reduction rules out a nonnormal odd Sylow after quotienting by the normal 2-core. The representation bound handles mixed linear and nonlinear tensor products via the determinant of a twist, and the count uses actual automorphisms in the Sylow signature step. The [prime-cube packet](../erdos1160-prime-cubes-ge5/) supplies the reusable cohomology chart and rank receiver.

Run `sh replay.sh` with Node.js and Python 3. The finite partition covers 448 exponents per shift, with minimum strict comparison margins of 25, 59 and 76 bits. The two exact rational programs check the low-cell bound and the analytic tail from exponent 448. These checks replay the numerical estimates, not the group-theoretic proof in Lean. No novelty-priority claim is made.
