# Sparse halves in binary Cayley graphs: an exact spectral reduction and finite cutoff

**Written restricted result; not Lean-verified, independently reviewed, or a solution of Erdős #128 in general.** Every triangle-free Cayley graph on F₂^r with r≤8 satisfies the sparse-half bound n²/50. A counterexample on F₂^9, should one exist, must extend to a maximal aperiodic generating set of size 127 or 129. Degree 127 requires nonzero xor of the generating set. The proof exhausts necessary spectral moment conditions, not the actual graphs in dimension nine.

## Exact optimum in this graph class

Let n=2^r and S⊆F₂^r\{0} be the sum-free generating set, of size m. Triangle-freeness is equivalent to sum-freeness. For a half, let z be its ±1 sign vector. Its sum is 0, and its number of induced edges is (nm+zᵀAz)/8 for adjacency matrix A; expand the indicator (1+z)/2 and use regularity. The eigenvalues of A at characters χ are λχ=Σ_(s∈S) χ(s). The least nontrivial eigenvalue lower-bounds zᵀAz/n, and equality holds because the minimizing nontrivial character itself is balanced and ±1-valued. Therefore
```
 minimum half edges = (n/4) min_{χ≠1} |S∩ker χ|.
```
A counterexample requires min kernel size at least H=floor(2n/25)+1, hence λχ≥L=2H−m for every nontrivial character. Its nontrivial eigenvalues are integers congruent to m modulo two. The all-character moments of orders one, two and three are 0,nm,0, because S excludes 0, each element is its own inverse, and there are no additive triples in S. Removing the principal eigenvalue m leaves moments (n−1,−m,nm−m²,−m³).

The quadratic-weight cubic moment bound immediately gives λ_min≤−m²/(n−m) when m>0, hence a kernel with at most floor(m(n−2m)/(2(n−m))) generators. At r≤7 the exact integer test verifies this is at most floor(2n/25) for every degree up to n/2. The empty S is immediate; sum-free S has m≤n/2 because a translate by any element of S is disjoint.

## Period reduction and the cubic integer test

A counterexample can be extended to a maximal sum-free set, since adding edges cannot reduce the minimum edge count of any half. A nonzero period subgroup reduces the rank: in the quotient the normalized λ values at inflated characters are identical, and every other eigenvalue in the original graph is zero, by cancellation in each period coset. The least nontrivial quotient eigenvalue is negative for nonempty S, from its first moment, so the normalized minimum half density is unchanged. [Davydov–Tombak's theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=669&wshow=paper), as restated in [Lev, Theorem 1](https://arxiv.org/html/2301.06750), gives a nonzero period for maximal sets whenever m>n/4+1 at rank at least four. Thus success in lower ranks reduces the current degree search to m≤n/4+1.

For any a≡m (mod 2), the integer-grid polynomial (x−L)(x−a)(x−a−2) is nonnegative at every allowed nontrivial eigenvalue. Its moment sum must therefore be nonnegative, a stronger test than x²(x−L)≥0. At n=256 the simple moment bound leaves only m=62,63,64,65 after the period reduction; respective a=2,1,0,1 give strictly negative sums −22192, −22176, −13568, and −15360. This closes r≤8. At n=512 analogous cubic tests leave only m=124,…,129.

## The xor classes narrow rank nine to two degrees

Let g be the xor of all elements of S. The parity of the weight of the binary word (1−χ(s))/2 equals (1−χ(g))/2; thus λχ≡m mod4 on χ(g)=+1 and ≡m−2 mod4 on χ(g)=−1. If g=0 all eigenvalues belong to the first grid, and shifting L to the next grid point and using adjacent root spacing four rules out m=124,…,128 by the same cubic test.

For nonzero g, both character groups have size n/2. Put f=1[g∈S], c=|S∩(S+g)|, and d=|{(x,y,z)∈S³:x+y+z=g}|. Weighted character orthogonality gives for sign σ=±1 the group moments before removing the principal character:
```
(n/2, σ n f/2, n(m+σ c)/2, σ n d/2).
```
Subtract (1,m,m²,m³) only from the plus group. Each group is constrained by its own cubic nonnegative on the mod-four grid. The elementary necessary conditions used are: c even by the fixed-point-free pair swap; if f=1 then c=0 by sum-freeness, otherwise c≥2 by maximality; d≤m² since x,y determine z. The ordered triples with repeated elements contribute 3m−2 only if f=1, by inclusion-exclusion on x=y, y=z, x=z (otherwise none). All other triples lie in orbits of size six under permutation. Thus d≥f(3m−2) and d≡f(3m−2) mod6. With each (f,c) fixed, the cubic sign conditions are exact lower and upper integer bounds on d. The [exact replay](check-cubelike-moments.mjs) tests all these possibilities, excluding 124,125,126,128 also in the nonzero-xor case. It leaves only degrees 127 and 129; neither remaining degree is claimed feasible. The cubic and mod-four conditions concern potential Fourier spectra, not a complete construction or exhaustive graph enumeration.

There is no priority or whole-conjecture claim. The next obstacles are ruling out the surviving Fourier profiles or finding an actual sum-free generating set attaining one.
