# One crossing support makes exact residual rank hard

December 8, 2026. Abstract divisible-mass model. No fixed-decoder realism, measured performance, Lean, or priority claim.

The exact worst-rank algorithm in [the laminar dossier](https://github.com/derekblair/math-proofs/pull/359) uses known completed scores and disjoint residual mass pools with explicit supports. Each pool can distribute its budget arbitrarily over its support. In this note, all rivals win ties against the focal item (a fixed tie rule), unless explicitly considering strict overtaking.

**Theorem.** It is NP-complete to decide whether some residual allocation gives the designated item a rank worse than k, even when deleting just one residual support makes the other supports laminar. Thus guaranteed top-k membership is coNP-complete in this model. The hard instances have disjoint two-item local supports and one all-rival root support, plus one crossing support; all unnormalized weak-threshold inputs can be integral.

## Reduction

Take positive SUBSET-SUM weights a_1,…,a_n, total T, and prescribed target A with 0<A<T. For each i use rivals o_i and s_i with a private pair pool of mass B, where B>T+A. Add a flexible root pool of mass X=T−A supported on every rival, and a crossing pool of mass Y=2A supported only on the s_i. The focal item has no residual support. Choose its known score F at least max_i(B+2a_i). Set the known rival scores so o_i requires B+a_i more mass to tie F, and s_i requires B+2a_i.

We ask whether n distinct rivals can tie or exceed the focal score. No pair can supply both such rivals: even using the full local B, their total additional need from the two global pools exceeds B>X+Y. Thus reaching n requires exactly one rival per pair. Let w be the sum of a_i for the selected s_i. Even after giving each selected rival all its local B, the selected o_i need at least T−w from the flexible pool, while the selected rivals together need at least T+w from both global pools. Consequently
```
T−w <= X = T−A,       T+w <= X+Y = T+A,
```
so w=A. Conversely, with a target subset of weight A, give each chosen rival its local B. Assign flexible mass to the chosen o_i to supply exactly T−A, and crossing mass to the chosen s_i to supply exactly 2A. This ties all n chosen rivals, as required.

Deleting the support of the crossing pool leaves the root and disjoint pairs, which are laminar. Sizes and numerical bit lengths are polynomial. Divide all known scores and residual masses by their positive total if a normalized representation is desired. For n named rivals, a rational max-flow test on the pool-to-rival incidence network verifies feasibility in polynomial time: cap each chosen rival's output to the sink at its deficit and ask whether the sum of deficits can be sent. Unused residual mass can be assigned after the test without reducing any rival's score. This proves NP membership and hence the complementary guarantee result.

Strict overtaking is also hard: lower F by ε=1/(2n+1) while holding rival baselines fixed. An exact subset still succeeds strictly. In the reverse direction, selecting two from one pair remains impossible; slack nε<1 cannot overcome a unit gap in the integral T−w or T+w inequalities. Strict feasibility for a named subset can be checked by rational linear programming with a common positive slack. This version does not rely on priority in a tie.

## Integral pseudo-polynomial algorithm

For general laminar remaining supports and a single crossing pool restricted to a subset S, a tree DP tracks two integer budgets: flexible external units a and units b usable only on S-leaves. Add each node's own pool to its flexible budget; split both budgets among its children. A leaf receives both kinds if it is in S, or flexible only otherwise. Compute the maximum number of quotas satisfied by repeated two-dimensional max-plus convolution across children. Resource states mean *at most* the stored budgets; unused supply can be restored afterward. At the root take no outside flexible supply and the entire exceptional restricted budget. For fixed successful rivals, max-flow integrality ensures this discretization is exact when masses and deficits are integers.

With P nodes, total ordinary budget B_total and exceptional budget M, direct child convolution takes O(P(B_total+1)^2(M+1)^2) operations and O(P(B_total+1)(M+1)) storage, given the laminar tree. This is pseudo-polynomial, not polynomial in binary bit length. Rational inputs may be scaled to integers, but the sizes can grow. No strong NP-hardness claim is made.

## Reproduction and related work

Replay from this dossier with `node check.cjs > /tmp/crossing-rank.log && diff -u check.log /tmp/crossing-rank.log`. The authored diagnostic brute-forces all n-rival subsets and uses a separate literal node-capacity max-flow oracle. On 160 seeded positive-integer instances, the number of feasible rival selections equaled the number of exact subset-sum solutions; 45,912 rival subsets checked (44 yes and 116 no instances). The proof does not depend on the controls.

Known generalized hardness for lower-quota assignments appears in [Arulselvan et al.](https://arxiv.org/abs/1412.0325); [laminar classified matching](https://www.keisu.t.u-tokyo.ac.jp/data/2015/METR15-21.pdf) and [laminar resource allocation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2019.26) are closely related but use different objectives. The December 8 search did not establish novelty of the exact one-support boundary. This result neither certifies fixed decoder probabilities nor claims a general runtime lower bound for specific deployed ranking systems.
