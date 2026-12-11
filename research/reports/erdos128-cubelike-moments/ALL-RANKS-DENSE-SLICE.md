# All ranks: the sharp dense slice and a 1/48 universal cubelike bound

**Written deduction from published structure, not Lean-verified or independently reviewed.** Every triangle-free Cayley graph on a binary vector space with N vertices has a half spanning at most N²/48 edges. If its degree exceeds N/4, the stronger N²/64 bound holds and is sharp. This does not reach the conjectured N²/50 in all binary densities, let alone resolve general Erdős #128.

## Degree above N/4

Extend the sum-free generating set S to a maximal sum-free set T. Finding a sparse half for T also gives one for S, since S has a subset of the edges. The density of T still exceeds 1/4. If T has a nonzero period, take its full-period quotient; its density and its normalized optimal half edge count are unchanged, as proved in [the Fourier reduction](PROOF.md). The quotient cap stays maximal (otherwise lift an extension) and is aperiodic. In ranks at most three, the [integer bound in the reduction](PROOF.md) gives zero; handle N=2 directly. In higher rank, [Davydov–Tombak's periodicity theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=669&wshow=paper) now gives an aperiodic maximal cap of size M/4+1, where M is the quotient order.

Use [Bruen–Wehlau, Long Binary Linear Codes and Large Caps in Projective Space, Theorems 3.16 and 11.15](https://doi.org/10.1023/A:1008346303015). Theorem 3.16 gives a codimension-two subspace H∞ disjoint from this cap. Maximality implies their quasi-maximality hypothesis with respect to H∞. By Theorem 11.15, either one of the three hyperplanes through H∞ meets the cap in exactly one point, or one meets it in at least M/8+1 points. The projective dimension in their notation is one less than the vector-space rank. The three hyperplane intersections partition T because H∞ is disjoint. In the second case the sum of the other two intersection sizes is at most (M/4+1)−(M/8+1)=M/8, so one is at most M/16. In the first case 1≤M/16 for rank at least four. By the exact character formula, the quotient therefore has a half with at most M²/64 edges, and the normalized bound lifts to the original.

The generating set consisting of the four coordinate vectors plus their xor in F₂^4 is sum-free. Every nonzero linear character has at most four of the five elements outside its kernel (their xor is zero), and a character testing parity of all four coordinates attains four. Thus the optimal half coefficient for this Clebsch graph is exactly 1/64. Its periodic lifts attain the same coefficient with degree fraction 5/16.

## Degree at most N/4 and the remaining window

The nontrivial least eigenvalue moment bound in [the reduction](PROOF.md), with α=|S|/N, gives a half coefficient at most α(1−2α)/(8(1−α)). For 0≤α≤1/4 the inequality against 1/48 reduces to (1−3α)(1−4α)≥0. The same bound is at most 1/50 when α≤(29−√41)/100: multiplying by the positive denominator gives 50α²−29α+4≥0. Combined with the sharp dense case, any cubelike counterexample must have degree density in the narrow window
```
(29−√41)/100 < α ≤ 1/4.
```
A smallest-rank counterexample can be chosen maximal and aperiodic. The [rank-nine exact replay](RANK-NINE-INTEGER-SPECTRA.md) closes this entire remaining window through 512 vertices. No priority claim for the dense-case corollary or the universal 1/48 bound.
