# Faster exact searches for perfect-power successors of powerful numbers

The full [Erdős #366](https://www.erdosproblems.com/366) question asks if a positive square-full n can have cube-full n+1. We check selected families where n+1 is itself a kth power. These finite exclusions are not a proof for the infinite families and do not cover all cube-full integers. The separate all-cube-full search through 10^27 should not be confused with the larger exponents in this table.

| Exact restricted successor | Largest base tested | Largest successor | Forward pairs |
|---|---:|---:|---:|
| a³ | 10^16 | 10^48 | 0 |
| a⁴ | 10^15 | 10^60 | 0 |
| a⁵ | 10^9 | 10^45 | 0 |
| a⁶ | 10^13 | 10^78 | 0 |
| a⁸ | 10^9 | 10^72 | 0 |
| a¹⁰ | 10^9 | 10^90 | 0 |
| a¹² | 10^9 | 10^108 | 0 |

## Factor and batch instead of scanning every base

Fix k as a constant and factor a^k−1 into its cyclotomic values. For a prime not dividing k, two factors cannot share it: their two vanishing factors would make the derivative of X^k−1 vanish modulo p, but that derivative is kX^(k−1), nonzero at its root. Check the total valuations at the finitely many primes dividing k directly; for all other primes correctness is equivalent to each stripped factor being powerful.

Start with a−1, which must be powerful away from the exceptional primes. It uniquely has form g u²v³, where g contains only exceptional primes, u and v omit them, and v is squarefree. This generator visits O_k(sqrt(A)) bases a≤A, by the convergent geometric sums over g^(−1/2) and v^(−3/2). Finish with the exact product/remainder tree algorithm in cubic-quartic/: the largest factor degree is at most φ(k) and an A^(φ(k)/5) prime cutoff suffices. With near-linear arithmetic and bit-size-adjusted batches, total soft-O(A^(1/2)+A^(φ(k)/5)) bit time beats direct enumeration of Θ(A) bases whenever φ(k)≤4. For the cubic/quartic branches this is soft-O(A^(1/2)), or soft-O(X^(1/6)) and soft-O(X^(1/8)) respectively with successor cutoff X. This is a comparison with the simple exact scan on the same restrictions, not a lower bound for competing algorithms or a faster exponent for the unrestricted problem.

DisjointPolynomialRoots.lean checks the derivative obstruction over any field and all seven integer factorizations. The companion material proves the finite-exception normal form and exact prime cutoff mathematics in Lean. C++ checks the large finite intervals; a direct prime-power recursion without the normal-form generator matches counts and base sums independently, and a separate Python factorization cross-check covers every base through 1000 for all seven exponents. The measured small pure cubic comparison in the companion README is exact on the same 3,000,000 inputs: 1.823 and 1.865 seconds for direct scanning versus 0.013 and 0.023 seconds for the optimized method. No universal wall-clock claim.

## Replay

Use C++17, GMP, Python 3 and the verified branch pair: Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set MATHLIB_ROOT to that built Mathlib checkout and LEAN_BIN to the corresponding direct Lean binary, then run bash replay.sh. The historical 4.27 pair recorded in cubic-quartic/MATHLIB-REVISION.txt remains unverified; see the parent dossier for the remaining master 4.35.0 port. This reruns the five added exponent branches, quartic enumerator with both implementations, independent counts and sums including the cube census, the cube lower-size checks, and Lean. To rerun the full main exact cube test through a=10^16 too, use bash replay.sh full; it may take considerably longer. The included pure48.log is the fresh complete sweep with the corrected 128-bit wheel: 287,066,780 first-factor candidates, base checksum 957228343156998067013971, and 141,677,706 wheel survivors, with zero root or batch hits. The candidate count and checksum are unchanged. A separate exhaustive direct-residue audit explains the new survivor count: 201,662,151 old survivors minus 102,089,865 incorrect accepts plus 42,105,420 restored incorrect rejects equals 141,677,706. The audit is independent of the product-modulus computation; the fresh GMP run tests all corrected survivors. No unrestricted conjecture or full Lean certification of the executions is claimed.
