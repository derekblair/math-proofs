# Exact record-growth obstruction for threshold order fragmentation

This is a representation limit for [bidirectional order fragmentation](BIDIRECTIONAL-FRAGMENTATION.md). It concerns strategies that emit every Cartesian combination of consecutive constant group-score intervals on a chosen opposite-half order, with optional literal enumeration of excluded pairs. It is not a lower bound on exact counting by arbitrary algorithms.

## Exact optimum for independent paired gates on a fixed split

Take n=2m inputs x,y in {0,1}^m, split as displayed, and m bottom threshold gates g_i=x_i∨y_i. Give them distinct powers of two as score weights, so any actual gate transition changes its family score. Assign every gate to a right-oriented or left-oriented family, choosing any order of the appropriate opposite half independently for each family. Empty groups can be discarded. Let N=2^m, a be the number of right-assigned gates, and r_X,r_Y the numbers of families emitting left and right records, respectively.

A right-assigned family with k gates has at least 2^k−1 boundaries at which its underlying y-bit signature changes, in any order of all y. At each such boundary, let S be the nonempty set of changed coordinates. For uniform x, the family output changes unless x_i=1 for every i∈S, hence with probability at least 1/2. The expected number of emitted intervals from that family is therefore at least
```
  f(k) = 1 + (2^k−1)/2 = (2^k+1)/2.
```
It is attained: arrange the family y-coordinates by a binary reflected Gray code, with all assignments to other coordinates contiguous within each Gray vertex. Exactly 2^k−1 boundaries change projected bits, each in precisely one coordinate. This is a statement about the average number of intervals, not about every row attaining its pointwise minimum in that order.

For a fixed row the family interval counts multiply in this representation. Their random variables depend on disjoint sets of x coordinates and are independent. Hence for any fixed family sizes k_i on this axis the optimal total number of left records is exactly N ∏_i f(k_i), attained by choosing Gray orders independently for those families. The same proof gives optimal right records from left-oriented families. For fixed a and r_X the product is minimized by group sizes differing by at most one: moving one unit from u to v when u>v+1 reduces 2^u+2^v and keeps 2^(u+v) unchanged.

In particular, with r=r_X+r_Y, the combined optimum Q obeys both
```
  Q ≥ 2N · (3/2)^(m/2),
  Q ≥ 2N · 2^((m−r)/2).
```
Use f(k)≥(3/2)^k (convexity applied to the k-th powers of 1 and 2) and f(k)≥2^(k−1), then the arithmetic/geometric mean for the two axes. The first bound is attained by singleton families split equally when m is even; for r=o(m), a balanced two-family Gray choice gives the second bound's leading exponent 3m/2−o(m).

## The exponent obstruction survives literal fallback

Let F_X rows and F_Y columns be omitted. Literal work charged for their union is NF_X+(N−F_X)F_Y. It is at least N(F_X+F_Y)/2, because 2F_X F_Y≤N(F_X+F_Y). For each left row, the records are at least 2^s where s counts right-assigned gates with x_i=0: every such vector occurs on the other side, family by family. The sum of these lower proxies over all left rows is N(3/2)^a, and each omitted row contributes at most N. Apply the same on the right. Thus record plus fallback work is at least half of the sum of all proxies, at least N(3/2)^(m/2), irrespective of r.

A stronger lower bound at small r does not rely on a few exceptional rows. Expand the product of family interval counts into terms choosing one or no projected boundary per family. Any nonzero term contributes on at least N/2^r_X left rows: each chosen boundary independently is active with probability at least 1/2. If F_X≤N/2^(r_X+1), every nonzero term retains at least half its contribution. The retained left volume is at least (N/2)·2^(a−r_X). If F_X exceeds that threshold, direct pairs touching those rows already exceed the same bound, since a≤m. The analogous right bound is (N/2)·2^(m−a−r_Y), so combined work is at least (N/2)·2^((m−r)/2). In particular the decomposition and literal fallback cannot give a 2^(n/2+o(n)) algorithm on this representation.

The bounds also hold if excluding assignments changes the opposite-axis orders. For the small-family bound, suppose K of N opposite assignments are kept. If p_i distinct projections survive in group i, their product is at least (K/N)2^a: each possible joint selected-bit signature has at most 2^(m−a) preimages. The mean interval product over all own rows is therefore at least (K/N)2^(a−r_X). Removing at most N/2^(r_X+1) own rows still preserves half of each nonzero boundary-product term. Literal fallback on the missing opposite columns and kept own rows contributes at least (1−K/N)N²/2, restoring the bound. Larger own omissions already have enough direct cost.

For the all-family bound, weight each original pair in a row with s active right-assigned gates by 2^s/N. On retained opposite columns, at most N/2^s columns share one active signature. The row's retained records therefore cover the total weight of its retained pairs. Literal fallback pays at least as much as the weight of its missing pairs, including all pairs on any omitted row. This gives N(3/2)^a from that direction even with pruned opposite orders; use the larger of the two directions. In fact if both a and m−a are positive, charge both row and column weights simultaneously. Each omitted pair has combined weight at most (2^a+2^(m−a))/N≤1, so the combined work is at least N[(3/2)^a+(3/2)^(m−a)]. Singleton families attain it without fallback. For m≥4 a one-sided orientation has directional lower bound N(3/2)^m, no smaller than the balanced two-sided sum, so choosing floor/ceiling-balanced singleton orientations gives the exact global record-plus-fallback optimum. This optimum statement is only about the literal representation measure, not the best counting algorithm.

## All balanced splits can be forced without changing the decision function

For an arbitrary integer-score circuit [S≥θ] on 2m inputs, add every unordered pairwise OR gate on the original input bits, number these q=binom(2m,2) gates by j=0,…,q−1, and replace the score with
```
  S' = 2^q S + Σ_j 2^j OR_j,         θ' = 2^q θ.
```
These q new gates and coefficient bit lengths are polynomial. The function is unchanged because the added integer score lies in [0,2^q), including ties and negative S. Every balanced variable split then has m disjoint cross pair ORs among the added gates, by selecting a perfect pairing from the complete bipartite cross edges. For any assignment of the circuit's gates to families on either side, restrict attention to those selected pairs in each family. Their breakpoint contributions survive: the low-digit value uniquely gives all the family's added gate bits, and the scaled old score cannot cancel a nonzero difference of low digits. Empty selected families contribute the trivial factor one. Apply the preceding lower bounds to the selected independent pairs, with the actual family count (which only weakens the small-r bound). Thus changing to some other balanced split or reseating gates into overlapping useful orders does not rescue this raw score representation within the stated partition method. Gate families here are a partition as in the algorithm, rather than an arbitrary signed redundancy decomposition.

The construction is artificial and can be stripped by the known quotient floor(S'/2^q)=S. Also the paired-gate fixture itself has independent coordinate scores and can be counted by a different factored method. These limitations are integral to the claim and no general SAT or semantic threshold lower bound is implied.

## Verification

`node fragmentation-lower-bound-replay.js` checks 720 seeded family/direction partitions, 1,440 attaining Gray lifts, 12,960 sampled joint fallback budgets and all retained counts on adversarial omitted largest-record subsets, plus 600 arbitrary opposite-axis pruning budgets. It also checks 171 unordered balanced splits of complete-OR examples and 535,808 adjacent comparisons for noncancellation. `lean ORFragmentation.lean` checks the exact Boolean flip identity, the finite pair-union charge, and the bounded-residue identity (Lean 4.34.1, no custom axioms). The full combinatorial bound is given above, not formalized. Classical Gray code background: [Transition Restricted Gray Codes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v3i1r11). No first-discovery claim.
