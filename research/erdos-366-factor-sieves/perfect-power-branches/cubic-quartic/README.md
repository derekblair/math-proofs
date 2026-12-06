# An exact faster search for the pure-cube branch of Erdős #366

The full question is whether some positive square-full n has cube-full n+1. This package handles only the subcase in which the cube-full number is a **perfect cube**, a strictly stronger premise. No forward example was found with cube base a≤10^13, i.e. square-full n=a³−1 with n+1≤10^39. In the reverse direction, the only examples with cube base a≤10^12 are the two known ones, 8→9 and 12167→12168. Neither computation resolves the unrestricted question.

## Exact reduction

For a≥2 write

    a³−1 = (a−1)(a²+a+1),     a³+1 = (a+1)(a²−a+1).

The two factors share no prime other than 3: the quadratic factor is congruent to 3 modulo the linear one. Moreover, 3 divides either both factors or neither. When it divides both, the quadratic factor is exactly 3 modulo 9, and the product already has 3-adic exponent at least two. Therefore checking that the product is powerful is equivalent to checking both factors outside 3.

Write the first factor uniquely as 3^j u²v³ with u,v positive and prime to 3, and v squarefree. This is possible exactly when each prime away from 3 has exponent zero or at least two; v takes precisely the primes with odd exponent at least three. Enumerate only those first factors in the requested interval. Divide the quadratic by 3 exactly when the first factor has a factor 3; then run an exact powerfulness test on the remaining quadratic. The wheel only rejects quotients divisible by p but not p². The GMP batch test uses the prime-product cutoff: after eliminating all primes ≤floor(X0^(1/5)) for a quadratic bound X0, the remaining integer has at most four prime factors with multiplicity, and if powerful is a square or cube. Previous work supplies the product and remainder tree mathematics.

## Complexity and measured comparison

For a≤A, the first-factor count is O(A^(1/2)) by a geometric sum in j and the convergent sum of v^(−3/2), versus Θ(A) bases in direct enumeration. The quadratic cutoff prime product is O(A^(2/5)) bits. With quasi-linear integer arithmetic and appropriately sized product/remainder batches, the resulting bound is soft-O(A^(1/2)) bit time, i.e. soft-O(X^(1/6)) when X denotes a³, versus viewing all Θ(X^(1/3)) cube bases in the direct scan. This is a speedup over that explicit scan for this precise subproblem, not a lower bound on all competing methods or a new exponent for scanning all cube-full successors.

Two interleaved runs on the same a≤3,000,000 range found zero forward pairs. Direct exact checks traversed 2,999,999 bases in 1.823 and 1.865 wall seconds; optimized runs enumerated 4,706 first-factor candidates in 0.013 and 0.023 wall seconds. These observed times depend on the machine and background load. Repeat by compiling the two executables as in replay.sh and running direct_pure fwd 3000000 and pure fwd 2 3000000 14.

For the principal forward computation, a separate prime-power enumeration counts 9,050,013 first-factor candidates in the bound, matching the optimized search. Of those, 4,464,190 survive the corrected wheel. The previous uint64 modulus overflowed; the repaired implementation computes both the modulus and its residue in unsigned 128-bit arithmetic. An exhaustive direct-residue audit restores all 1,303,743 wrongly rejected candidates and rejects the 3,160,814 wrongly accepted candidates. The generated count and base checksum are unchanged, and the fresh exact forward and reverse runs retain zero forward pairs and the two known reverse examples. Exact C++ checked the large run; the Lean kernel checks the number-theoretic factorization, first-factor normal form and wheel identity, not the C++ execution. An elementary direct trial-division loop through a=5000 and an independent direct full-integer batched check through a=100000 agree in both orientations.

See [Erdős #366](https://www.erdosproblems.com/366) for the original unrestricted question and known reverse examples. The [previous general exact search](https://raw.githubusercontent.com/techno-optimist/erdos-frontier-atlas/main/certificates/erdos-366/README.md) uses general cube-full candidate generation and per-number small-prime testing; this adaptation uses the displayed two factors only for the pure-cube branch. No global priority claim is made.

Replay requires Python 3, a C++17 compiler, GMP and a matching Lean/Mathlib pair. The forward fix is verified with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, matching the branch manifest. Set MATHLIB_ROOT to that built Mathlib checkout and LEAN_BIN to the corresponding direct Lean binary, then run bash replay.sh. The historical Lean 4.27 / MATHLIB-REVISION.txt pair remains unverified; the master 4.35.0 port is separate work.

The replay also runs `wheel_audit.py` against the compiled `wheel_q` function. Its oracle uses direct residues modulo each prime square, without a product modulus; it covers the complete forward 10^13 and reverse 10^12 first-factor domains, arithmetic boundaries and 100,000 deterministic samples. To include all 287,066,780 candidates in the 10^16 forward domain, run `python3 wheel_audit.py --output wheel-audit-large --large`. This audits wheel decisions; the separate GMP search is still needed to test the surviving quadratics.
