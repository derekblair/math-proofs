# Exact polynomial-space counting of linear extensions in O*(2.478^n)

For an explicit n-element labeled poset, the number e(P) of linear extensions can be computed exactly in **O*(2.478^n)** bit time and polynomial space. The same bound gives deterministic lexicographic rank and unrank, and expected-time unbiased uniform sampling. This improves the previous [2.4889 polynomial-space plain counter](linear-extensions-polyspace.md). It does not improve the jump histogram or its conditional sampler.

The new branch uses the order polytope of [Stanley](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf), not the exponential-space counting approaches. For earlier same-model context see [Kozma and Tan, §6](https://arxiv.org/html/2611.23653v1#S6), which reports 2.7693 for polynomial-space counting. The [Oka exact branch](https://arxiv.org/abs/2608.19505v2) is an exponential-space comparison and not the same claim. No latest-priority claim is made.

## 1. Integrate independent satellite intervals

Let A be any antichain and Q its induced complement of size q. In the order polytope of P, conditional on the coordinates t of Q, each a∈A is constrained just to an interval
```
[max predecessor coordinate, min successor coordinate].
```
The default endpoints for no predecessor and no successor are 0 and 1. All its predecessors and successors lie in Q, and every predecessor precedes every successor, so the interval is nonnegative. The intervals are independent given Q because no two elements of A are comparable. The volume e(P)/n! is therefore the integral over Q's order polytope of the product of interval widths, since each extension contributes one order simplex of volume 1/n!.

Expand that product by choosing either the upper or negative lower endpoint for each satellite, dropping zero lower terms. Stream the at most 2^|A| outcomes rather than keeping any expansion table. Work for one endpoint choice. On the simplex of a fixed linear extension of Q, the upper endpoint (when nonconstant) is the first successor, and the lower endpoint is the last predecessor. At a prefix ideal S, let c(S) count chosen uppers whose nonempty successor set meets S, and chosen lowers whose nonempty predecessor set lies wholly in S. This is the sum of monomial exponents already assigned to coordinates of S. It depends only on the ideal, not the preceding order.

Successive integration in the simplex 0≤t_1≤...≤t_q≤1 gives precisely
```
∏_{nonempty prefix ideals S} 1/(|S|+c(S)).
```
Indeed after integrating the first j positions the denominator for the j-th integration is j plus the sum of the monomial powers in those positions. Constant endpoints contribute no power. Thus each term of the volume expansion can be evaluated by weighting every nonempty ideal S with D/(|S|+c(S)), where D=lcm(1,...,n); the denominator always divides D. On an interval of ideals L⊆R, split after half the new labels, sum the products of the two child values over midpoint ideals S, and do not count the incoming endpoint L. Each weighted Q extension occurs exactly once. At the end multiply the signed sum by n!/D^q. The result is an integer e(P).

## 2. Matched pairs reduce the weighted midpoint bound

Suppose Q contains M disjoint prescribed comparable pairs. Track which pairs remain wholly free at each subproblem. If it has k free labels and r intact pairs, set its potential to Φ(k,r)=4^k(2/3)^r. For a split, each intact pair has only three possible statuses relative to the left ideal: neither, the lower label only, or both. Stream those statuses (two choices for unmatched free labels), then check cardinality and the rest of the ideal constraints.

For a chosen child, a whole pair in that child contributes factor 2/3 and the other two choices contribute one, so the sum of its potentials over the relaxed states is at most
```
4^ceil(k/2) · 2^(k−2r) · (2+2/3)^r ≤ 2 Φ(k,r).
```
The condition on each midpoint can only reduce this sum. Enumeration work at a node is also bounded by its potential times polynomial input work. Adding both children costs only a fixed factor per recursion level, and there are O(log n) levels, hence the whole recursion uses O*(Φ(q,M)) time. No subset memo is retained. The reference code streams the matched states before checking ideals; merely enumerating every unconstrained midpoint is not needed.

All partial integer values are bounded in magnitude by 2^n n! D^n, since there are at most n! partial extension orderings, weights at most D, and at most 2^n expansion terms. Thus bit sizes and space are polynomial. 

## 3. Combine two deterministic branches

Compute a maximum-cardinality matching in the **undirected** comparability graph, in polynomial time and space by [Edmonds's blossom algorithm](https://doi.org/10.4153/CJM-1965-045-4). Its unmatched labels form an antichain. With M matching edges, choose those unmatched labels as A and the 2M matched labels as Q. The volume branch uses time
```
O*(2^(n−2M) · 4^(2M) · (2/3)^M) = O*(2^n (8/3)^M).
```
When the matching is larger, use the independent ideal-vector counter's [Bound A](linear-extensions-polyspace.md), which costs O*((5/2)^n(24/25)^M). Choose the volume branch for 23M≤5n and Bound A otherwise. The two exact rational inequalities
```
2^23 (8/3)^5 < (1239/500)^23,
(5/2)^23 (24/25)^5 < (1239/500)^23
```
prove the advertised 2.478 base.

Lexicographic unranking examines the minimal vertices, counts the completion block after each predecessor choice on the remaining induced poset, subtracts skipped block sizes, and advances. Rank uses the same counts for all smaller legal choices. There are at most polynomially many calls on posets with ≤n labels, no shared exponential table. A uniform finite rank obtained via exact random-bit rejection sampling gives unbiased uniform extension sampling with expected polynomial random-bit overhead. This is **not** a jump-conditioned unranking statement.

## 4. Checks and limits

- `python3 linear-extensions-volume.py` tests 1,250 exact counts and 1,250 literal maximum matchings, including both count branches and the actual streamed matched recurrence. It tests 258 exact lexicographic rank/unrank round trips.
- `python3 linear-extensions-volume-independent.py` checks 1,150 exact outcomes for independently chosen antichains against a literal ideal DP, and all rational base comparisons. Its memoization is test-only.
- `AntichainVolumeCount.lean` kernel-checks the two exact rate comparisons and the local pair and endpoint algebra. The full continuous volume, decomposition and algorithm proof are written mathematics, not end-to-end Lean. No benchmark or novelty priority claim.
