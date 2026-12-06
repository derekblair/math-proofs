# Every majority-prefix cut can have vanishing normalized inversion flux

Consider a candidate approach to the 1/3–2/3 conjecture that averages minority probabilities over the crossing incomparable pairs of a prefix of a majority order. If every incomparable pair is unbalanced, the >2/3 directions give a strict total order and every such prefix average is <1/3. The tempting converse bound asks for some prefix average at least 1/3. It fails even at width two: **no positive uniform constant** works, even when the whole majority order is strict.

## Exact family

For m=2^r−1, r≥1, take the disjoint union of a chain A of length m and a chain B of length m+1. Uniform extensions are uniform interleavings. Number both chains from 1.

Delete a uniformly chosen B entry from a uniform interleaving. The result is a uniform interleaving of equal chains: each resulting word has the same number 2m+1 of choices for a marked insertion. In every such coupling, original B_i occurs no later than new B_i, and original B_{i+1} occurs no earlier than new B_i, relative to the retained A vertices. Symmetry in the equal-chain model shows both Pr(B_i<A_i) and Pr(A_i<B_{i+1}) are at least 1/2. They cannot tie: the total extension number binom(2m+1,m) is odd, because 2m+1=2^{r+1}−1 and all coefficients of (1+x)^(2^{r+1}−1) are odd (multiply by 1+x in F₂[x]). All cross pairs follow by monotonicity of events along each chain. Thus the strict majority order is B₁,A₁,B₂,A₂,…,B_m,A_m,B_{m+1}.

Let a majority prefix contain a A-elements and b B-elements. Thus a=b or a=b−1. The expected number of inversions crossing the prefix equals the sum over prefix vertices of their expected rank minus their canonical rank. Indeed each extension contributes one for each outside element before a prefix element; within-prefix rank contributions sum to the same value in every extension. The expected rank of A_i is 2i and that of B_j is 2j(m+1)/(m+2): the gaps between elements of one chain form a uniform weak composition of the other chain's length and therefore have the same mean. Canonical ranks are respectively 2i and 2j−1. Hence:

* Expected crossing inversions = b(m+1−b)/(m+2).
* Number of crossing incomparable pairs = a(m+1−b)+b(m−a).

The second expression is at least b(m+1−b): if a=b, discard the nonnegative second summand; if a=b−1, it is (2b−1)(m+1−b). At the first and last singleton cuts equality holds. Thus the **maximum** normalized flux over all proper prefixes is exactly 1/(m+2).

This refutes aggregate unweighted prefix-inversion lower bounds; these posets still have balanced pairs. Selectively weighting the comparisons or retaining the individual probabilities remains possible.

Run `node check-vanishing-prefix-flux.js`. The replay uses exact hypergeometric word counts at each position h=i+j−1 to obtain each comparison, then accumulates its inversion contribution along all crossed cuts. It checks the strict majority order, formula above, and exact maximizing value for m=1,3,…,255. General proof written; no Lean or priority assertion.
