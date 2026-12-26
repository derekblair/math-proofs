## Additional arithmetic reduction

For each root candidate u, its incoming and outgoing branches are
disjoint proper components B. Let Q_in,Q_out be exact queue needs using
the certified component capacities. A host vertex of indegree in
[Q_in,31−Q_out] allows all queues to be seated directly in its in/out
neighborhoods. Therefore any possible counterexample tournament must
have all scores in the complement A of the union over root candidates.

To test compatibility with a tournament, process allowed scores a in
increasing order. The DP state (k,S) lists count and sum of an initial
prefix; appending j copies of a is allowed when the endpoint sum is at
least choose(k+j,2). Every intermediate equal-value prefix then also
satisfies this bound by concavity. Total score must be 496. A no-state
verdict is decisive because every tournament has all these necessary
sorted-score bounds (sum of indegrees of its k lowest vertices includes
choose(k,2) internal arcs). Realizability of a surviving DP state is not
asserted or needed.

Next let a be the lowest allowed score and b=31−the highest allowed
score. Any surviving host has minimum semidegrees at least (a,b).
Trim t=16−min(a,b) original leaves of the target. The remaining tree
is connected of order 17−t and greedily embeds with the minimum
semidegree at least 16−t. Suppose r trimmed leaves are still pending.
For the next one, its parent has at most 16−r other occupied images.
If the parent has at least 17−r−s known opposite neighbors already
embedded, where s is the relevant in/out semidegree lower bound, then
at most s−1 of its compatible seats are occupied, so it can be restored.
The exact reverse deletion search picks an ordering of t distinct
original leaves verifying this condition for each one. At the step
where the reverse search has removed r−1 final leaves, count all
opposite neighbors of the current parent except those r−1. The leaf
under consideration is not itself opposite; all other vertices in
its count will already be embedded at its forward restoration.
Both tests are deterministic sufficient rules, and a rejection by
them merely continues to the full adaptive mathematical kernel.

## Twelve-leaf result

At n17, ℓ12 the exact coarse tally is 984 underlying skeletons,
1,689,264 grouped signed masks = 494,846 gamma + 1,087,810 direct
+ 106,608 raw residue. The score law removes 59,009, the semidegree
repair removes 30,654, leaving 16,945 raw candidates (15,959 oriented
normalized). Grouped adaptive width≤7 accepts 15,952 with 68,362
successful model checks. All seven surviving types pass at host32
width8, with exactly 25,096 checked models each. Thus this entire
leaf stratum satisfies the sharp 2n−2 capacity. It is not a claim
about ℓ9–11 or end-to-end Lean.

The seven types also have a separate structural check. Each has
four source-side centers q_i pointing to a common hub p, and twelve
original leaves. In pure cases either p has no private leaves and
each q_i has at least two private outleaves summing twelve, or p has
four private outleaves and each q_i has two. In the one mixed case
p has no leaves and the q_i have three,three,three,two outleaves,
with one extra inleaf at the two-outleaf center.

In any 32-tournament define H by outdegree≥14; |H|≥5 by averaging.
If L=V−H is nonempty and every member of L has at most four H
predecessors, its mean outdegree would be at least
|H|−4+(|L|−1)/2=(|H|+23)/2>13, impossible. If L is empty, averaging
inside H suffices. Thus choose a hub with five H predecessors.
For the pure p-no-leaf case use four of them for the q_i.
Each available free outgoing pool has size at least ten; any at
most three demands total at most ten. The union of all four pools
has size at least ceil((56−6−4)/4)=12 by counting all q-outarcs
and subtracting the arcs internal to the q cluster and into p.
Apply Hall with cloned demands. In the mixed case reserve an arc
x→q from two of the five predecessor seats for the special inward
leaf x and its q; choose the other three centers. Each q has at
least nine free outgoing positions, and total outward demand is
eleven. Their union has at least ceil((56−6−4−4)/4)=11. Hall again.

For p with four outleaves we need p outdegree≥10 and four H
predecessors. If h=|H|≥9 choose p∈H by induced averaging. If h≤8,
suppose no such p in L. Put u=# vertices of L with outdegree≤9
and l=|L|=32−h. Each other member of L would send at least h−3
arc heads into H. The difference of the resulting lower bound
choose(l,2)+(h−3)(l−u) and upper bound 9u+13(l−u) on total
outdegree in L is l(h−1)/2+(7−h)u>0 for 5≤h≤8, impossible.
Use four H predecessors as q_i. The p pool has at least six
available for four leaves; any proper subset of centers involving
a q_i wants at most ten and has at least ten via that q_i; over
all five the union contains at least ceil((10+56−10)/5)=12.
Hall finishes. This argument does not rely on the 25,096-model
replay; both independent treatments are present.

