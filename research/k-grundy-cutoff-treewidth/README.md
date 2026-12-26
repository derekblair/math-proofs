# Threshold-witness cutoffs for k-Grundy domination on bounded treewidth

**Status:** written algorithm and exact finite model checks. Independent review, Lean, and priority pending. Distinct follow-up to #395/#396; those reviewed pins remain unchanged.

## Theorem

For a finite simple graph G of n vertices and treewidth d and a threshold k≥1, the maximum length of an ordinary, total, Z-, or L-k-Grundy sequence is computable in deterministic time

    2^{O((d+1) log(d+2) + (d+1) log(k+1))} n.

For d≥1 this is equivalently 2^{O(d log(d+2)+d log(k+1))} n, fixed-parameter tractable jointly in d,k. The case d=0 is trivial. This is for domination sequences, not Grundy coloring; no claim about a higher-order local-L definition or single-exponential dependence. The connected-final-selected-set versions have the same bound by the partition product noted in #396's review.

## Two kinds of cutoff

Write E(u,w) for eligibility of witness w for row u, and C(u,w) for whether u contributes to the count at w. Ordinary uses closed/closed, total open/open, Z open/closed, L closed/open. A sequence of distinct rows is legal if each row u has some E(u,w) for which fewer than k earlier rows satisfy C(.,w).

For every selected row u create an event L_u; for every vertex w create two cutoff events R_w^+ and R_w^−, endpoints of cuts in a strict total order of the events. Require:

- at most k selected rows with C(u,w) precede R_w^+;
- at most k−1 selected rows with C(u,w) precede R_w^−;
- every selected row u has some eligible witness w such that L_u precedes R_w^+ if C(u,w) holds, or R_w^− if C(u,w) does not hold.

These are exactly equivalent to a legal k-Grundy sequence. For soundness, if counted u precedes the plus cutoff, it contributes one of at most k counted rows, so fewer than k counted rows precede u. If uncounted u precedes the minus cutoff, at most k−1 counted rows precede the cutoff, hence also u. For completeness, from any legal row order place R_w^+ immediately after the kth counted row (after all rows if fewer than k), and R_w^− immediately before the kth counted row (after all rows if fewer). Multiple markers at the same gap can be ordered arbitrarily. Every legal counted witness row is no later than that kth counted row; every legal uncounted witness row is strictly before it. Hence every legal row satisfies some cutoff. The two marker families handle L self-footprinting, where a row is eligible without contributing to its own count. Reusing cap k for that self marker would wrongly accept a row with exactly k earlier counted neighbors.

## Tree decomposition DP

Lift every original bag to contain L_u,R_u^+,R_u^− for each original vertex u in it, so bag size at most 3(d+1). Every eligibility or counting relation concerns one original vertex or two adjacent vertices and is processed exactly once at an introduce-relation event with its copies present. A nice decomposition may be obtained from a width-O(d) approximation and enlarged by a constant factor.

For each bag keep:
- whether each left event is selected, and for selected ones a bit saying whether a satisfying witness relation has been processed;
- a count for each cutoff, accumulated among processed counting relations whose left event is selected and precedes that cutoff, in 0..k for plus, 0..k−1 for minus;
- a total order on the selected left events and all cutoff events in the bag.

The score is the number of selected left events already forgotten. It is maximized over realizations by a total order in the processed subtree, respecting all local counts and witness constraints on forgotten events.

Transitions:
* Introduce left event: select it or not; if selected, place it in any gap of the bag order, initially unsatisfied. Introduce cutoff: insert in any gap and initialize count 0.
* At a relation event for (u,w), if selected and counted, increment each earlier-than-marker count for which L_u precedes that marker, rejecting overflow. If eligible and selected, set its satisfied bit whenever the correct type of cutoff follows L_u. This is allowed even if the relation also counts; the cap is always checked.
* Forget left: require satisfaction if selected, add one to score if selected. Forget cutoff: all its counting relations have been processed and its cap enforced, so remove it. Remove corresponding event from the order.
* Join: children agree on selected membership and total order. OR the satisfaction bits, sum the counts (reject overflow), and add scores. Processed relations are disjoint and forgotten left events are disjoint. The child orders merge by splitting at the common bag events and concatenating their interior blocks in each interval. No relation joins distinct child interiors by the separator property, so this preserves every checked orientation, count and witness. Conversely a parent's order restricts to compatible child orders.

Induction gives the exact optimum at the empty root. Reconstruct a global total order and selected rows using argmax transitions and interval merging; the cutoff equivalence certifies legality.

At bag size b, at most 4^b (k+1)^b b! signatures suffice. Naively testing pairs at joins squares this count but preserves the asymptotic exponent. Other transitions have polynomial overhead in d and the decomposition has O(dn) nodes up to polynomial factors in d; sparse bounded-treewidth graphs have O(dn) edges. Korhonen's treewidth 2-approximation runs in 2^{O(d)}n time. Counts can be capped by n if k is greater; the standard word-RAM bound assumes threshold fits in a machine word (otherwise read and cap first). To require the final selected set to be connected, add a partition of selected physical row copies by processed graph connectivity and a completed-component flag, with no other component after closure. The Bell-number factor is 2^{O(d log(d+2))}; this is for final connectedness, not connected prefixes.

## Prior work

- Herrman and Smith, *Extending Grundy domination to k-Grundy domination*, arXiv:2212.09861v1, defines the four threshold variants. https://arxiv.org/html/2212.09861 . The counterexample in #399 is to their k-Z/forcing equality, not an algorithmic obstruction to this DP.
- Scheffler, *On the Parameterized Complexity of Grundy Domination and Zero Forcing Problems*, arXiv:2508.18104v5, Corollary 36 and concluding directions, solves ordinary k=1 cases with quadratic treewidth exponent and discusses threshold variants. https://arxiv.org/html/2508.18104v5 .
- Bonamy et al., arXiv:1707.01470, uses permutation signatures for directed feedback vertex set, the known join-order technique.
- Drafts #395 and #396 include the matching/unique-witness treatment at k=1 (also local-L). Here the cutoff formulation treats arbitrary multiplicities without requiring k copies of each witness; the width is independent of k. A live search located no explicit earlier combined bound, but priority is not established.

## Exact diagnostic

Run python verify.py. The reference directly recurses over selected subsets. The second method exhausts row orders, independently enumerates permissible gaps for each marker, and checks witness coverage by the rightmost permissible gap. Exhaustive graphs through order four and 100 seeded order-five graphs, all k=1..n and four variants, give 3,140 exact optimum comparisons. A separate local negative control checks why L-self needs cap k−1. This verifies the cutoff equivalence on small instances, not a full implementation of the general tree-decomposition DP.
