# Exact searches for perfect-cube and perfect-fourth successors in Erdős #366

These two special cases use a factor forced to be powerful away from one exceptional prime, then test the remaining factors. Both apply only to the indicated perfect powers, not all cube-full integers. The unrestricted conjecture [#366](https://www.erdosproblems.com/366) remains open.

* Perfect cubes: no square-full predecessor through a³≤10^39; see the main README for the reverse control and complete cube replay.
* Perfect fourth powers: no square-full predecessor through a⁴≤10^60.

For a≥2, factor a⁴−1 into (a−1)(a+1)(a²+1). The factors have no common odd prime in pairs. At 2, either the product is odd or 2 divides both linear factors and already contributes at least two to the total valuation. Thus the product is powerful iff all three odd parts are powerful. The first factor is uniquely 2^j u²v³ with u,v odd and v squarefree. The generator computes the odd part of a+1 and the odd part of a²+1; if a is odd, the latter requires division by exactly one 2. Each is tested exactly using the batch cutoff or equivalent direct trial cutoff proved in the cube README.

An independent prime-power enumeration matches the 86,497,493 first-factor candidates at a≤10^15. Only 46 have powerful odd part of a+1. Every one of those 46 has a specific odd prime dividing a²+1 with exponent one. The replay verifies the prime witnesses by deterministic recursive Pratt certificates using only integer arithmetic. Lean kernel checks quartic_forward, odd_base_quadratic_two_exact, the exponent-one remainders, and a normal form allowing any finite set of exceptional primes. It does not check the full C++ enumeration end to end.

Algorithmic bound: generation O(A^(1/2)) for a≤A by the same geometric and convergent sums as in the cube case. Batched divisibility of all residual factors requires at most a quadratic prime cutoff O(A^(2/5)), and a soft-O(A^(1/2)) bit time implementation follows by applying the batched test at both subsequent stages. The actual fourth-power executable uses direct exact trial division on the middle factor for simplicity, not that stronger worst-case runtime implementation; a second application of the existing batch tree gives the claimed asymptotic design. The exponents expressed in the bound X=a^k are soft-O(X^(1/6)) for cubes and soft-O(X^(1/8)) for fourth powers, versus scanning Θ(X^(1/3)) or Θ(X^(1/4)) bases, respectively. These are exact-restriction comparisons, not an improved exponent for the unrestricted problem.

The same idea works as a first-factor filter for any fixed exponent k in a^k−1: no prime outside the factors of k divides both a−1 and 1+a+...+a^(k−1), so the non-exceptional prime part of a−1 must be powerful. The enumeration remains O_k(A^(1/2)). The eventual residual-test cost depends on the factorization and degrees of the remaining polynomials; no general equal-cost claim.

See README.md for requirements and exact benchmark. Run the extended replay with bash replay.sh after setting MATHLIB_ROOT as documented there.
