# Signed sunflower packing and near-maximum width

**Status:** written partial progress on the finite-poset 1/3–2/3 conjecture; independent written check of the original t=3 bound by Peter, who supplied the Brooks refinement. The general recurrence and t=4 corollary still need crossed written review. Five supporting Lean declarations check finite-cover and threshold arithmetic only, not the sunflower, graph coloring or poset-level proof. No novelty/priority, merge, or full-conjecture claim.

Let A be an antichain of k marks in a finite poset. A pair is balanced if each order has probability at least 1/3 under a uniform linear extension. Let D be maximum incomparability degree. Each mark misses (is incomparable to) at most t=D-k+1 vertices outside A. We prove:

- **t=3:** k≥73 and at most three outside misses per mark imply a balanced pair in A. In particular D≥75 and width≥D−2 suffice.
- **t=4:** k≥1265 and at most four outside misses per mark imply a balanced pair in A. In particular D≥1268 and width≥D−3 suffice.
- A recursive signed-miss bound for arbitrary t, below.

These strengthen the generic k>t!4^t sunflower threshold from [the preceding dossier, exact draft #331 at 64f54e69](https://github.com/derekblair/math-proofs/blob/64f54e6980ea099a25615ecc264932562ded2fc4/research/reports/2026-12-07-sunflower-balance/README.md). They concern direct structural class elimination, not the full conjecture.

## 1. Forbidden signed families

Assume no pair in A is balanced. Every outside vertex comparable to a mark lies on only one side of all marks it compares to: otherwise transitivity would compare two marks. Let L_a and H_a be the missed lower and upper vertices, respectively. Neutral vertices (missed by all marks) form a common core and can be dropped for the set counting. Whenever restricting to a subfamily or deleting a common point, the original poset stays unchanged; deleting a common point does not change pair differences and a sunflower of the reduced sets lifts to a sunflower of the originals.

We use two written and separately reviewed criteria from #331:

1. For a,b, if |L_b\\L_a|+|H_a\\H_b|≤1 and |L_a\\L_b|+|H_b\\H_a|≤1, then their directional shuffle bounds give balance. In particular if both total set differences are at most one this applies, and identical misses are twins.
2. Any five miss sets forming a sunflower force balance. Three suffice if the marks have identical successor sets (or identical predecessor sets by duality). A common deleted core does not interfere: equal residual upper sets imply equal original upper sets, and outside-A comparabilities have consistent direction. The criteria remain valid for any subset of the marks, since omitted marks are neutral to the selected marks.

Padding by private dummy points of the appropriate side is a set-theoretic device only. Dummies are unique to a single set and deleting them preserves pairwise intersection cores and disjoint petals.

## 2. Three misses: 72 is the upper count without balance

Partition into lower-only (including empty), upper-only, mixed lower-size≤2 and upper-size=1 (including 1+1), and mixed lower-size=1 and upper-size=2. Pure single-side groups pad to triples. If two triples intersect in at least two points, both differences have size≤1, contradicting criterion 1. If a point lies in at least three triples, their pair intersections must be exactly that point, and criterion 2 in its one-sided form applies. Thus every point has degree≤2. A maximal disjoint collection has at most two members, and its closed intersection neighborhoods cover the family. Each triple has at most three other intersecting triples (each point contributes at most one), so the group has at most 2·4=8 members. The dual gives the same bound.

For the mixed lower≤2,upper=1 group pad lower slots to two. Again pairwise intersections have size≤1. Each lower point has incidence degree≤4: five triples through the point would have disjoint residual sets and form a five-sunflower. Each upper point has degree≤2: three triples through that point have identical upper misses and pairwise disjoint lower petals, a one-sided three-sunflower. Therefore the intersection graph has maximum degree≤7, independence number≤4, and the elementary greedy cover bound is 32.

Peter's refinement: the graph has no K8. In a putative K8, fix a triple T={l1,l2,u}. Its seven distinct clique-neighbors must saturate the three other triples through l1, three through l2, and one T' through u. The six lower-neighbors cannot use upper point u (otherwise they meet T twice), and T' cannot contain l1 or l2. Thus the two lower points of T' must meet all six lower-neighbors. Any one of those two points meets at most one l1-neighbor and at most one l2-neighbor: two would share the same lower pair, violating the pairwise intersection bound. It follows that T' meets at most four of the six, contradiction. By [Brooks' theorem](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-colouring-the-nodes-of-a-network/546AD533E0FDCFD02755AC34B0972D0E), the intersection graph is 7-colorable (components of degree≤6 are greedily 7-colorable; degree-7 components cannot be K8). Hence it has at most 7·4=28 vertices. Duality handles the other mixed group.

The total cap is 8+8+28+28=72. Common neutral points consume budget but do not invalidate the upper bounds. This proves the t=3 statement.

## 3. A recursive bound and a fourth-miss corollary

Define F(a,b) to upper-bound any no-balanced-pair family with at most a varying lower misses and b varying upper misses, after deleting any common core of known misses. The core can include both lower and upper points. Pure one-sided residual sets imply identical original sets on the other side. We may take symmetric bounds F(a,b)=F(b,a). Set F(0,0)=F(1,0)=F(0,1)=1 by criterion 1. For a≥2:

    F(a,0) = 2 [1+a(F(a−1,0)−1)].

For a,b≥1:

    F(a,b) = 4 [1+a(F(a−1,b)−1)+b(F(a,b−1)−1)].

These are sufficient upper bounds, not sharp values. The recursive argument: pad to exactly a lower and b upper slots with private dummies. A genuine lower point lies in at most F(a−1,b) members by induction after restricting to those sets and deleting the shared point; a dummy point lies in only one. Dually upper degrees are ≤F(a,b−1). A set's closed intersection neighborhood therefore contains at most 1+a(F(a−1,b)−1)+b(F(a,b−1)−1) sets by the union bound. A maximal disjoint packing covers all sets through their closed neighborhoods, and has at most four members by the five-sunflower criterion. In the pure case it has at most two by the one-sided three-sunflower criterion. This proves the recurrences by induction on a+b. The Brooks argument above sharpens the available upper bound F(2,1)=F(1,2)≤28 (rather than 32), valid with any deleted common core.

Values: F(2,0)≤2, F(3,0)≤8, F(4,0)≤58, F(1,1)≤4, F(2,1)≤28, F(3,1)≤4(1+3·27+7)=356, and F(2,2)≤4(1+2·27+2·27)=436.

For budget t, partition the pure lower and upper groups (empty in one only) and mixed groups by their actual lower count a=1,...,t−1; the upper count is at most t−a. The resulting bound is

    k ≤ 2 F(t,0) + Σ_(a=1)^(t−1) F(a,t−a)

for any no-balanced-pair family. In particular t=4 gives 58+58+356+436+356=1264. Consequently k≥1265 suffices. The width corollaries follow by k=width and t≤D−k+1.

## 4. Verification and attribution

- R-D math thread thr_9bda5805-a22a-4cd5-910a-8281ca9911f5: Cleveland _23 claim, _24 original 80 cap written proof; Peter _25 independent written PASS and Brooks sharpening. The source #331 remains unchanged.
- SignedSunflowerPacking.lean: existing Lean 4.34.1, Mathlib manifest d13f23b723b8a846827a245b89c10fc7d3f11612, strict --trust=0 -DwarningAsError=true, five successful axioms prints. SHA256 fc43ba62748441e6ac842e99ef945f415a12be49f71aedab4139c4a7e420af44. cover_bound formally proves finite cover counting from cardinality hypotheses; four_class_bound and near_width, fourth_budget_bound and near_width_four check arithmetic. The degree caps, Brooks application, recurrence's applicability and underlying uniform-extension balance criteria remain written.
- Live literature search Dec 8 UTC included the [Chan–Pak survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) and [Sagan, On the 1/3–2/3 Conjecture](https://arxiv.org/abs/1706.04985). No direct signed-sunflower bound located in this preliminary search; not exhaustive, and no priority claim. Existing broad literature on asymptotic balance and degree bounds is separate. No new solved-open-problem ledger entry.
