# Most-balanced-first Gold partition is false, even at width two

**Counterexample scope.** In some width-two posets, two comparisons give a Gold partition, but no such certificate can begin with a globally most-balanced comparison. This refutes the greedy strengthening, **not** Peczarski’s Gold Partition Conjecture or the 1/3–2/3 conjecture.

For a fixed comparison let its minority event be its less frequent outcome in a uniform linear extension. Its balance is the size of that event divided by the total number of extensions. The greedy strengthening would require the first comparison to maximize this number among all incomparable pairs, then allow any fixed second comparison.

## The poset

Use vertices 0 through 13. For each vertex v, bit u of the v-th entry below is 1 iff u is a strict predecessor of v:

```
[0, 0, 1, 3, 5, 15, 31, 63, 255, 95, 767, 1023, 4095, 1791]
```

The relation is strict and transitive. The chains (0,2,4,6,9,10,13) and (1,3,5,7,8,11,12) partition its vertices, and 0 and 1 are incomparable, so its width is exactly two. It has 806 linear extensions and 16 incomparable pairs. Its maximum minority count is 288, attained only by `6<5` and `9<7`.

## Why the best marginals fail

For minority events A and B of the second and first comparisons, with p(A)≤p(B) and denominator N, the [fixed-comparison test](../poset-gold-certificate-screen/GOLD-ORDER.md) is

    |A \ B| + 2|B| ≥ N.

Indeed the largest first branch has N−|B| orders, and its two leaves have |A \ B| and N−|B|−|A \ B| orders. The first term is at most |B|, so only the second can fail. The smaller first branch is automatically safe because |B|≤N/2. This proves the criterion without any independence assumption.

For either maximum B, every possible A has |A \ B|≤196. The largest value is attained by `7<6`. Thus the left side is at most 196+2·288=772<806. A comparable second question vacuously leaves all 518 orders in the majority branch on one outcome, which also fails.

An actual Gold certificate is to compare 0 and 1 first, then 1 and 2. Minorities B=(1<0) and A=(2<1) have 281 and 244 extensions and are disjoint, since 0<2 is a poset relation. The test passes exactly: 244+2·281=806. The four leaf counts are 0,244,281,281, and the larger first branch has 525.

## Verification and extension to arbitrary size

`lean GreedyCounterexample.lean` checks the exact recursive extension generator against the remove-a-minimum relation, duplicate-free enumeration, the poset and chain partition, both maximizing pairs, rejection with **every** possible second minority event, and the displayed successful lower-balance certificate. The final theorem names are `GoldGreedyCounterexample.no_top_certificate` and `GoldGreedyCounterexample.lower_but_valid`. Lean 4.34.1 kernel replay uses only standard axioms. `node replay.js` independently enumerates all extensions as literal total orders and recomputes the full table.

Padding by any chain as an ordinal sum already gives arbitrary-sized examples with width two. More strongly, any ordinal sum of one or more copies of this poset, with optional singleton summands, is again a counterexample. A uniform extension restricts independently to the summands, and comparisons across them are deterministic. The global best minority mass is still q=288/806. A partner in the same summand fails as above. A partner in another summand, of minority mass p≤q, gives a score at most 2q+p(1−q)≤3q−q²<1, so it fails too. The Gold certificate within one summand remains valid.

## Literature scope

[Peczarski’s Gold Partition paper](https://link.springer.com/article/10.1007/s11083-006-9033-1) considers two comparisons without imposing this greedy choice; width two is a known positive class. [Gupta’s order-14 census](https://arxiv.org/html/2607.23926v2#S1.SS3) computationally checks the original Gold problem, not the prescribed greedy first question. [Greedy balanced pairs in N-free ordered sets](https://arxiv.org/html/2002.11604v2) studies a different distribution (greedy linear extensions). Fresh focused live Google results and original sources were inspected on 2026-12-01. No publication priority or minimality claim is made.
