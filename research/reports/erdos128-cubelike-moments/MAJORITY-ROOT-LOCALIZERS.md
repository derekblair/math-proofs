# Independent-set caps as rooted majority inequalities

**Status.** Written reduction with exact integer contraction checks. No new global sparse-half constant and no Lean verification.

At a target c of 253/10000, the previous uncolored flag search was still pursuing dense pseudodistributions. One late iterate had edge-probability parameter about 0.38505. The independence bound already forbids that, and it yields much more than a single global density row: it provides local inequalities for any strict majority of collections of rooted neighborhoods.

## The cap needed at this target

Write α for independence mass and β for the minimum unordered edge cost of a fractional half, with total vertex mass one. In [Razborov, Theorem 3.6 and §4.5](https://arxiv.org/pdf/2104.09406), for α≥3/8 the upper bound is α(1/2−α)/2, at most 3/128. For 1/3≤α≤3/8, the [already documented continuation of that argument](https://github.com/pma1999/erdos-128-sparse-halves/blob/main/README.md#what-is-new-here-and-what-is-not) gives
`
β ≤ 3α²/2 − 5α/4 + 9/32.
`
Indeed Case 1 of §4.5 bounds twice the cost by
`2(1/2−α)(b−α)+b(1/2−b)`; maximizing over b at 3/4−α gives the displayed continuation. The derivative in b for the last Case 2 bound at b=α is (1−3α)/2≤0, so the Case 2 bound is unchanged. The greedy completion bound (1/2−α)² is at most α(1/2−α)/2 for α≥1/3, and hence is also below the continuation. All of this is prior mathematics, not a new independence theorem.

The continuation is decreasing between 29/80 and 3/8. Its value at 29/80 is exactly 323/12800 < 253/10000. Thus a host with β above 253/10000 must have α<29/80. The statement for arbitrary weights follows from rational blowups and continuity: merge clone fractions into each original vertex, then adjust any small mass discrepancy by filling unused capacity or removing mass, with change in edge objective tending to zero. For integer half goals, use the previously described pipage rounding. In particular the host's normalized maximum degree and edge-probability density must be below 29/80, since every open neighborhood is independent.

## Majority sets and exact localizing rows

Fix a tuple of roots and a nonempty chosen subset S of their labels. Let M(S) consist of vertices adjacent to strictly more than half of the chosen root labels. If x,y belong to it then their two sets of adjacent labels meet. In a triangle-free host x and y cannot be adjacent. Thus M(S) is independent; the same argument works with nonnegative root weights and strict weighted majorities.

For any nonnegative rooted flag indicator F of the first seven sampled vertices, whose chosen labels S belong to the first six, an alleged counterexample must satisfy
`
E[F * (29 - 80 * 1{vertex 8 belongs to M(S)})] ≥ 0.
`
In with-replacement sampling the final vertex is independent of the observed flag given the sampled roots; the claim is just 29−80 times the mass of M(S). For injective order-eight rows, each labeled permutation contributes 29 if the eighth sample is outside the majority, and −51 if inside. The with-replacement versus injective error vanishes under balanced blowup. We also used the 3/8 cap as a weaker control.

Using the existing order-eight census, one-vertex neighborhoods at cap 3/8 furnished 431 distinct nonzero coefficient rows after gcd normalization. At cap 29/80, independent root subsets of sizes one, three, and five furnished 1,004 such rows. The stored late floating-point iterate was separated by 329 rows in the latter family, with strongest normalized residual about −0.02814; that iterate was never a feasible full SDP certificate. The [standalone integer replay](check-majority-localizers.py) directly checks 12 representative rows over 483,840 labeled permutations. These are additional exact necessary constraints, not a proof that the total cone separates all triangle-free hosts at this target.
