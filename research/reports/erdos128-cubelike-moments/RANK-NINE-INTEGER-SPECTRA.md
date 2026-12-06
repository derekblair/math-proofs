# Closing rank nine with exact integer spectra

**Written and exactly replayed, not Lean-verified or independently reviewed.** No binary Cayley counterexample to Erdős #128 has at most 512 vertices. The [previous reduction](PROOF.md) proves this through 256 vertices and leaves dimensions nine with two degrees: m=127 when the xor of S is nonzero, and m=129 with either xor. This note excludes all three cases. It does not prove the conjecture for general triangle-free graphs or for larger binary vector spaces.

## Fourth moments from paired codegrees

Write c(z)=|S∩(S+z)|. Fourier inversion gives the all-character fourth moment n Σ_z c(z)², and c(0)=m. For z≠0, c(z) is even by pairing x with x+z. Also c(z)=0 when z∈S. For any n_0 even nonnegative integers of sum T, the minimum square sum is
```
n_0 q²+(T−n_0 q)(2q+2),  q=2 floor(T/(2n_0)).
```
This follows by shifting two units from a larger entry to a smaller one until all entries differ by at most two. We do not require actual codegrees to attain this minimum. In the xor-zero branch apply it to the n−m−1 possible nonzero positions outside S and outside 0, with sum m(m−1). Subtract the principal eigenvalue's fourth power to obtain a lower bound on the nontrivial moment.

For nonzero g=xor S, orthogonality gives the split fourth moment at sign σ:
```
Σ_(χ(g)=σ) λχ⁴ = (n/2) Σ_{{z,z+g}} (c(z)+σ c(z+g))².
```
The right-hand sum uses each unordered pair once. Here the first three moments have already forced g∉S. Write c=c(g) and d=|{(x,y,z)∈S³:x+y+z=g}|. There are c/2 pairs entirely in S, contributing zero; m−c singleton-S pairs whose nonzero-side codegrees sum to d; the special pair {0,g} with values m,c; and n/2−1−m+c/2 other pairs whose combined codegrees sum to m²−m−c−d. For the plus group take the square-sum lower bound on each class; for the minus group discard the nonnegative other-pair contribution. Subtract m⁴ from plus for the principal eigenvalue.

We also have d≤(m−c)(m−c−1). Indeed no repeated entries give a triple summing to g since g∉S; the three entries lie in distinct g-cosets, since two in the same coset would force the third entry to be 0. None lies in a double-S coset: flipping that one entry by g would give a sum-zero triple still inside S. Hence all entries are drawn from the m−c singleton-S cosets, and two distinct selections determine the third.

## Exhaust every integral moment histogram

In a mod-four eigenvalue class let L be its minimum permissible eigenvalue, from the no-sparse-half assumption. For each a in that lattice use Q_a(x)=(x−L)(x−a)(x−a−4)≥0 on all legal x. Its sum is fixed by the four known moments of orders 0 through 3. If one eigenvalue x consumes more than this sum then x is impossible; if it consumes positive cost, its multiplicity is at most floor(sum/Q_a(x)). Combine all such caps. When testing the minimum fourth moment, an optional additional upper bound comes from (x−xmin)(xmax−x)(x−a)(x−b)≥0 with a,b adjacent in the reduced set; it has leading coefficient −1 and its lower coefficients use only known moments.

Sort possible eigenvalues by their caps, reserving at most four for the end. Recursively enumerate each remaining multiplicity from zero to its cap, or a smaller cap if the nonnegative cubic budgets already partially spent require it. After those counts are fixed, solve for the reserved multiplicities by Lagrange interpolation from the residual moments: a polynomial taking value one at one reserve and zero at the others reads exactly the desired multiplicity. Reject nonintegers and negative values, verify all four moment identities, and require the fourth-moment lower bound. These tests are necessary and exhaustive for the specified histogram search. They do not assume that a surviving histogram can be realized by any S.

For nonzero xor, no (m,c,d) has feasible histograms in both classes. For xor zero and m=129 one more condition is needed. For characters indexed by a binary vector x let w(x)=|{s∈S:x·s=1}|. It is even since xor S=0. The binary function q(x)=w(x)/2 mod2 equals binom(w(x),2) mod2, a quadratic form given by the sum of products of all pairs of coordinate linear forms. The quadratic sign sum has absolute value zero or 2^(9−r/2) for even r≤8. One direct proof squares the sum, writes the second argument as x+z, and sums out x. Only z in the radical of the polar bilinear form contribute; on the radical q is linear, so its sum is either zero or the radical's size. The alternating polar form has even rank r, proving the listed values. Since w=(m−λ)/2 and the principal sign is +1, this is a necessary exact test on the multiplicities. No histogram passes all tests, including this last branch.

The [solver-free integer replay](check-rank-nine-integer-spectra.mjs) tests the capped supports, both split fourth moments, the Vandermonde residuals and the quadratic sign sum. It uses no tolerances or floating optimization in a proof step. No novelty, full #128, or verified Lean claim.
