# Exactly when equal-cardinality Hall tests determine one-survivor perfection

Let n independent Fourier spectral laws share an alphabet of size q and let A_i(m) be the sum of their m largest atoms. In the ideal pure-phase model with all but one coordinate revealed, perfection means the product law can be written as a mixture of laws each uniform on one coordinate. By the one-survivor Hall criterion, this is equivalent to existence of nonnegative weights a_i summing to 1/q with
`Π_i A_i(m_i) ≤ Σ_i a_i m_i` for every 0≤m_i≤q.
For completeness, fix the a_i and construct a flow from each product atom of mass P(z) to the n cells (i,z_i), whose required masses are a_i. The usual Hall inequality for a set of cells bounds its demand by the probability of their union. Taking complements gives the displayed rectangle criterion; for fixed sizes the largest product mass is attained by sorted prefixes.

Consequently all diagonal tests `Π_i A_i(m) ≤ m/q` are necessary. The precise universal sufficiency range, over all product laws, is:

* n=1 or q≤2, for all remaining parameter choices;
* n=2 and q=3;
* no other pair (n,q).

For identical coordinate laws the diagonal tests suffice at every (n,q), using a_i=1/(nq) and geometric-to-arithmetic means. For n=1 perfection and the top-one test both force the unique uniform law. The q=1 case is automatic. For q=2 the only nontrivial diagonal test is the largest-atom bound. Write x_i=A_i(1) and assign greedy charges b_i=(1−x_i)Π_{j<i}x_j. Their sum is 1−Π_i x_i≥1/2. For every subset S the charges sum to at most 1−Π_{i∈S}x_i, since deleting earlier factors outside S only increases the charges, and the new sum telescopes over S. Scale all b_i down to weights a_i of sum 1/2. The nontrivial rectangle constraints are exactly Σ_{i∈S}a_i≤1−Π_{i∈S}x_i, with m_i=1 on S and m_i=2 elsewhere. For n=2,q=3 use the two-coordinate interval proof and the nine inequality checks in the neighboring note.

## Full-support counterexamples

At n=3,q=3 use these rows, divided by 13:
`(11,1,1), (7,4,2), (9,2,2)`.
The diagonal masses at m=1,2 are 693/2197 and 1452/2197, strictly below 1/3,2/3 respectively. But rectangles of ordered sizes (1,2,1) and (3,2,3) have masses 1089/2197 and 1859/2197. Their componentwise size sum is (4,4,4), so adding the inequalities would require 2948/2197≤4/3, false. This is a pair of ordinary Hall cuts; no optimization tolerance is involved.

For n=2 and any q≥4 use cumulative masses A(m)=m(q+1)/(q(m+1)) and B(m)=(m+1)/(q+1) for m≥1 and zero at m=0. Their successive differences are positive and nonincreasing. Every diagonal constraint is saturated. Rectangles (2,1) and (q−1,q) have componentwise size sum (q+1,q+1), but masses 4/(3q) and 1−1/q². Their sum exceeds (q+1)/q by 1/(3q)−1/q²≥1/(12q).

Both counterexamples extend to any larger n while keeping full support. For each extra coordinate choose top mass 1−ε with ε=1/(100n), spreading ε uniformly among its q−1 remaining atoms. Append size 1 to the first certificate rectangle and size q to the second, making the sum of sizes stay q+1 in every coordinate. The new diagonal masses only decrease. The first certified mass decreases by at most 1/100 of its old value: the multiplier is at least 1−(n−n₀)ε≥99/100 by the union bound, where n₀ is the core example size. For q=3, even (99/100)(1089/2197)+1859/2197 is strictly above 4/3. For q≥4, the lost mass is at most 1/(75q), strictly below the old margin 1/(12q). Thus the two-cut witness survives in every excluded dimension.

This classification is about simplifying the exact Hall model, not ruling out the full decision algorithm or adding a general criterion beyond it. The Lean file verifies the rational ternary witness and robust scalar margins, not the flow/quantum reductions. No deployed security, formal end-to-end result, or priority claim.
