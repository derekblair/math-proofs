# Exact integer placement frontier when at most two domains are omitted

Take m≥4 domains and N occupied physical sites, with at most one slot per domain per site and **no individual roster size caps**. From the [general identity-aware coverage theorem](MANY-DOMAIN-COVERAGE-AND-COMPOUND-CODE.md), a fixed topology with a privacy/outage budget that omits one or two domains is feasible exactly when every corresponding surviving domain set meets a required number of distinct sites. Here solve the integer optimization over arbitrary placements, with arbitrary colocations and no linearity restriction on the lower bound.

Let every (m−1)-subset of domains be required to meet at least N−A sites and every (m−2)-subset at least N−Q sites, for integers 0≤A,Q≤N. Set A=N if the first requirement is absent. Define
```
J = m(m−1)/2;
U = min(N, mA, m floor(Q/2)+(Q mod 2));
x = max(0,min(U,(JQ−N)/(m−2)));
F(S) = min(N+S, JQ−(m−3)S).
```
**The exact minimum logical slot count is**
```
3N − max(F(floor(x)), F(ceil(x))).
```
The floor and ceiling can be evaluated with integer arithmetic. This is an exact closed form for any m,N and both site budgets; neither a fractional relaxation nor a divisibility assumption. The conclusion does not give an optimum when individual rosters have fixed caps. It reduces to a two-point computation even though the number of possible site domain-sets is exponential in m.

## Proof

Sites of size at least three meet every (m−1)- or (m−2)-set of domains. Without roster caps we can shrink any site of size greater than three to any triple while retaining coverage, so an optimum uses only singles, doubles and triples.

Write s_i for the number of singleton sites of domain i, S for their sum, c_ij for the number of double sites occupied by exactly i,j, and C for the sum of all c_ij. The sites *not* hit by a domain set omitting one domain i are exactly its s_i singletons. For a set omitting i,j they are exactly s_i+s_j+c_ij. Thus the conditions are
```
s_i ≤ A;    s_i+s_j+c_ij ≤ Q.
```
The largest total possible S is U. The upper bound from pairwise singleton sums is clear when Q is even by summing all pairs. When Q=2q+1 is odd, if all s_i≤q then S≤mq. Otherwise let the largest be q+u for some u≥1. Each other s_i is at most q+1−u, giving S≤mq+1. Intersect with the individual caps A and physical bound N. Conversely, all S≤U can be realized by giving the m singleton counts the two integers surrounding S/m. If Q is odd and some count exceeds floor(Q/2), the bound S≤m floor(Q/2)+1 ensures exactly one larger count, so every pair sum stays at most Q. If Q is even all counts are at most Q/2. In both cases S≤mA ensures each count is at most A.

Fix any such singleton profile. Double sites can be filled independently on each pair, with integral capacity Q−s_i−s_j. These capacities sum to JQ−(m−1)S. Hence the largest attainable C is min(N−S,JQ−(m−1)S). Achieve it by filling pair capacities in any order until that total is reached. Fill the remaining N−S−C sites with any triple. There is no restricted individual roster to violate. The objective M counts positions, so M=S+2C+3(N−S−C)=3N−2S−C. Eliminating C therefore gives M=3N−F(S). The two linear branches of F have positive and negative slopes respectively (m≥4), and intersect at (JQ−N)/(m−2). Clipping the intersection to [0,U] and checking its neighboring integers proves the answer. The number of output multiplicities is O(m²); one need not materialize individual sites if counts suffice. The exact site plan can be paired with the already proved compound sharing construction for the corresponding coverage tests.

## Examples and scope

- Four domains, 130 sites, privacy against one domain and 63 physical sites, recovery after one other domain and 50 physical losses: r=m−2, Q=16. The unconstrained optimum is 294 logical slots, with 96 double sites (six equal pair counts of 16), no singletons, and 34 triple sites. At 50 physical losses, the earlier per-roster-63 model is impossible; the two models must not be conflated.
- Same example at 66 physical losses with one domain absent: Q=0, so every one of the 130 sites must hold at least three domains. The exact optimum is 390 slots and any triple-only placement attains it. Beyond 66 the required pair coverage would exceed the physical site count, regardless of roster size. At either example the all-online guarantee can be prescribed by choosing A rather than omitting its constraint; all singleton-free layouts already meet every (m−1)-set at all 130 sites.

The formula is a layout-size result, not a wire-size lower bound or an encryption claim. Mixed erasure/Byzantine budgets for zero-error recovery can be converted by [the e+2b theorem](EXACT-MIXED-FAULTS-AND-ALGEBRAIC-DECODER.md) if the selected gate construction is used. Direct exhaustive differential validation over m=4,5 and 0≤N≤5 checked 392,496 unlabeled multisets of arbitrary nonempty site types and 182 independent (m,N,A,Q) tests. Written proof, not Lean or independently reviewed. When the omitted-domain count grows beyond two, overlap capacities of distinct sizes interact and this two-branch argument does not apply unchanged.
