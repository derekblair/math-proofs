# Deletion of a release-one ideal under arbitrary two-sided rank windows

December 7, 2026. Generalizes the lower-release-only deletion coupling from [ReleaseWordCoupling.md](ReleaseWordCoupling.md) to arbitrary upper deadlines, and strengthens it to marginal and joint likelihood ratios using the independently reviewed [GeneralShiftedWindowCoupling.md](GeneralShiftedWindowCoupling.md), [RankWindowLikelihoodRatio.md](RankWindowLikelihoodRatio.md), and [JointRankWindowLikelihoodRatio.md](JointRankWindowLikelihoodRatio.md). This is a written structural theorem, not full 1/3–2/3 or CPC. No priority claim.

## Theorem

Let Q have m labels and absolute integer rank windows [r_y,d_y], with r_y≥1 (clip free releases at 1; deadlines may be infinite). Let x be minimal with r_x=1, its deadline arbitrary. Let A be constrained extensions of Q on slots [1,m], and B constrained extensions of Q−x on slots [1,m−1] with the **same numerical windows** for retained labels. Assume both nonempty. Then:

1. The uniform laws admit a coupling B(y)≤A(y) for every retained y simultaneously, equivalently prefix_t(A)⊆{x}∪prefix_t(B) for every t.
2. For each retained y, A_b B_a≥A_a B_b for a<b, where A_i,B_i are rank counts for y (likelihood-ratio order).
3. For any subset of retained marked labels and injective assignments u≤v coordinatewise, A(v) B(u)≥A(u) B(v), the joint pointwise comparable-vector likelihood-ratio inequality.

The same stochastic coupling and marginal likelihood-ratio order hold after deleting any ideal all of whose labels have release 1, provided original and final spaces are nonempty. The joint ratio inequality for multiple deletions also follows via the support exchange argument below and intermediate feasibility of fixed marked assignments.

## 1. Shared windows, moving-hole start

Weakly propagate releases along ancestors and deadlines along descendants without clipping at the right domain boundary. Propagating in Q or Q−x gives identical bounds for retained labels: x is minimal, its release is 1 so it cannot increase a retained release, and it cannot enter a retained descendant set. Its propagated release remains 1.

From ANY A-word remove x, leaving a hole at its former slot h. If h<m, choose the earliest occupied slot j>h with label y released by h. Such a slot exists: otherwise all m−h retained labels at positions >h would require slots >h in B, of which only m−1−h exist. Move y to h; its deadline remains satisfied by moving earlier. Any crossed predecessor would be released by h (weak propagation) and be an earlier candidate; a crossed successor cannot precede y in the current word. Thus the move across the hole preserves precedence among retained labels. Repeat until the hole is at m. The final legal B-word has every retained label no later than in the A-word. This is a nested start, not an assertion that the deterministic map preserves uniformity.

## 2. Connected case: same four-case local coupling

When both marginal word graphs have no interior tight interval, they are connected by the Hall connectivity lemma in GeneralShiftedWindowCoupling.md. Use the state space of nested prefixes A_t⊆{x}∪B_t, nonempty by Section 1. At each common adjacent swap index i the lower and upper swaps are at the SAME two numerical slots i,i+1. The original deletion four cases from ReleaseWordCoupling.md apply, now with the following two-sided legality checks.

- Common-common case: retained labels appear at the same slots in both words. Both release and deadline comparisons are identical.
- Common-extra case: the old extra label d appears earlier in B if retained, so it is released by i. If d=x, its release is 1, and incomparability with the crossed label follows from minimality and the fact that the crossed label precedes x in the A-word. When the B swap is legal it guarantees the common label can move to i+1, including its upper deadline. Therefore the compulsory A swap is legal. A lower-only move is safe if B's swap is illegal.
- Extra-common case: the common next label b is released by i when A's swap is legal. The new B extra e occurs after slot i+1 in A, so its deadline allows i+1 in B. Its order with b is opposite in the two words, proving incomparability. Hence the compulsory B swap is legal.
- Extra-extra case: run each legal swap separately at rate 1, as the original inclusion identities. At the final A-only swap, B has finished and containment is automatic.

The nested state space is closed under the generator and each legal marginal jump has exactly rate 1. A stationary joint law projects to symmetric connected marginal chains, so both projections are uniform. This proves 1 in the connected case.

## 3. Tight-block induction

If either marginal has an interior tight interval [a,b], it is contained in [2,m−1]. The weakly propagated raw windows of its tight labels T are wholly in [a,b] by interior clipping. If the tight interval came from A, x cannot be in T because r_x=1<a. Thus T consists entirely of retained labels. It fills the same slots in both spaces by capacity. If the block ends at m−1 and is a suffix in B, feasibility of B excludes any retained exterior successor; nothing in the factorization requires an unused slot beyond the block.

Factor each word law into internal T order and the compressed exterior, as in Section 5 of GeneralShiftedWindowCoupling.md. Every exterior predecessor of T is forced before the block and every exterior successor after it; compress the common slot interval. The same bounds on retained labels apply in both compressed spaces. x remains minimal, with release 1 (the block lies strictly after slot 1); any extra constraint from T can only tighten x's deadline, not its release. Weakly propagate again. Apply induction to the exterior deletion pair and use the same independent uniform internal T-word. The common increasing expansion preserves coordinatewise order. This proves 1 in general.

## 4. Marginal likelihood-ratio deletion comparison

Fix a retained y. Conditional on y occupying a common numerical slot t, remove y in both spaces and reindex the ordered common union of remaining slots increasingly by 1,…,m−1. The two new domains are [1,m−1] and [1,m−2]. Tighten predecessors' upper deadlines to t−1 and successors' releases to t+1 before compression, then re-propagate same windows after compression. x is still minimal and release 1; if y succeeds x, it only adds a deadline constraint on x. The deletion coupling from Sections 1–3 therefore applies to the conditional laws, giving coordinatewise earlier ranks in B for every surviving retained label.

At two adjacent common feasible y-ranks t,t+1, use the same swapping probability argument as RankWindowLikelihoodRatio.md:
- bad right neighbor at y=t means successor of y or release>t. In A this neighbor cannot be x, since x is minimal and release1. If bad at t+1 in A, its coupled retained B-slot is ≤t+1 but must exceed t, so it is also bad at t+1 in B. Hence right good probability in B≤A.
- bad left neighbor at y=t+1 means predecessor of y or deadline<t+1. If bad at t in B then the retained A-slot is ≥t but must be below t+1, hence also bad at t. Left good probability in A≤B.
- adjacent swap bijections in each word space give the corresponding forward and reverse counts. With positive swaps, the ratio A_{t+1}/A_t ≥ B_{t+1}/B_t follows.

Handle an interior tight interval by the exact common-block induction in Section 3. If y is internal, its normalized rank laws coincide. Otherwise expand the exterior comparison. If no such blocks, each word graph is connected, its y-rank support is an interval and every adjacent feasible step has a positive swap. The stochastic coupling orders support endpoints, so positive A_a B_b with a<b implies the entire interval lies in both supports. Multiply the adjacent ratios. This proves 2, including zero counts.

## 5. Joint likelihood ratios

The common-support and monotone Hall-path proof in JointRankWindowLikelihoodRatio.md carries over with the following modification to support exchange.

Fix retained marked assignments u≤v with A(u),B(v)>0. Apply weak propagation of the pinned ranks; retained bounds are common between A and B for each assignment, while the deadline of minimal x may change. All lower and upper bounds are nondecreasing with u→v; every propagated retained window is nonempty in the opposite domain (deadlines≥1, releases≤m−1, by endpoint feasibility), and x's release1 and deadline monotonicity give a nonempty window for A(v).

For A(v), proper prefixes [1,h] are bounded by A(u) because deadlines only increase. On intervals [l,h] with l>1, x cannot be counted since its window contains slot 1. All counted labels are retained and their windows in B(v) lie inside [l,h]∩[1,m−1]. Hence Hall capacities hold. For B(u), proper suffixes [l,m−1] are bounded by B(v) because releases only increase under u→v; intervals ending before m−1 are bounded by A(u) (the latter may include x too, only strengthening the capacity bound). Thus A(v),B(u) are both feasible.

In each space the decreasing-target-rank one-mark path from u to v stays feasible by the Hall-path lemma (the proof is for any fixed constrained poset/domain). The decreasing-target order is a function of (u,v) alone, so the same path applied separately to A and B puts every intermediate in both spaces. At each step condition all OTHER retained marks to common singleton rank windows. Minimal x still has release 1 after propagation, and the single-coordinate deletion MLR of Section 4 applies. Multiply positive count ratios along the path to get 3.

## 6. Multiple free-release ideal deletions

Delete the prescribed ideal D along a linear extension of D, so each deletion is of a current minimum with release 1. Throughout this proof propagation is WEAK, r^prop(y)=max of raw releases of ancestors including itself, not the optional strictly strengthened release 1+depth. Every ancestor of a deleted ideal member belongs to D and has raw release 1; hence every remaining member's weak propagated release is exactly 1. Pinned retained marks cannot be its ancestors because D is an ideal. The same argument works at each intermediate deletion. The strict-propagation version would require extra capacity arguments, but is not used here. All intermediate spaces are feasible if original and final are feasible: from any current word remove the next such label, and use the moving-hole algorithm. If a hole h could not progress, every label after h would have release>h and therefore none could belong to the remaining release-one ideal. All those labels would remain in the final space, whose slots >h are even fewer than in the immediate shortened domain, contradicting final feasibility. Thus each single deletion is valid.

Compose the stochastic couplings by disintegration; all retained ranks decrease simultaneously. The marginal likelihood ratio order composes by ordinary one-dimensional LR transitivity on nonempty rows. For the joint ratio of two fixed retained assignments u≤v with positive endpoint RHS, the Hall support-exchange argument of Section 5 also applies directly between the original and final domains: all deleted labels have release1 and hence cannot be counted in any interval starting after 1, all retained labels have common bounds, and prefixes/suffixes are controlled as there. So both u,v are endpoint-feasible in both domains. For each fixed assignment, the same moving-hole argument gives feasibility in every intermediate after propagating its singleton windows; a pinned label at a slot s>h cannot move into hole h because its release is s, so every pin remains fixed (and any predecessor pin crossed by a candidate would violate the weakly propagated release). deleted minima retain release1, since all their predecessors are within D and no retained marker can precede a deleted ideal member. Chain the single-deletion joint ratios.

## 7. Combined ideal deletion and arbitrary earlier domain translation

The theorem also composes with the general shifted-window comparison without assuming any intermediate feasibility. Start with Q on [1,m], let D be an ideal whose raw releases are at most 1, and finish with Q−D on [1−h,m−|D|−h], h≥0, sharing the original raw numerical windows on retained labels. Suppose both spaces nonempty. Then the stochastic coupling and joint comparable-vector count-ratio inequality hold between these endpoint laws.

First delete D at the original start slot 1. If the moving-hole algorithm at an intermediate deletion were blocked at hole j, all labels after j would have release>j, hence survive in the final space (remaining D labels are released by 1). They cannot fit in the final domain, whose last slot is even earlier, a contradiction. Thus the shortened space with start 1 is feasible; translate it left h using the general domain support interval and shifted-window coupling.

For joint ratios, fix u≤v for retained marks with positive RHS A(u)B(v). The two vectors lie in the common slot range, which is therefore nonempty. Use endpoint support exchange as in Section 5: A(v) prefixes are bounded by A(u), while intervals starting after slot 1 exclude all D labels and are bounded by B(v); B(u) suffixes are bounded by B(v), other intervals by A(u). If raw retained releases below 1 are changed by weak propagation through D, the additional bounds are at most 1 (no D member has a retained predecessor). Hence thresholds strictly above 1 are unaffected; on the original start-1 domain the difference does not alter any legal word. Retained deadlines agree between the two posets, as no retained label precedes an ideal member. This is exactly what the support exchange uses. Marked singleton constraints can be propagated in both without affecting deleted labels' free releases. Both crossed endpoint assignments are thus feasible.

For each fixed marked assignment u and v, the moving-hole proof then gives every intermediate deletion at start 1. On the final residual poset restore the original absolute windows (do not permanently clip free releases at 1); the start-1 legal words are unchanged. The fixed-assignment translated support interval gives feasibility throughout the remaining left shifts. Multiply the adjacent joint likelihood ratios with positive denominators. This proves the endpoint theorem even for several deletions and several shifts at once.

In an ordinary poset this applies to an arbitrary fixed marked rank vector and ideal D disjoint from the marks. Delete the marks first; their exterior windows give common raw cutoffs, with no marked predecessor of a deleted ideal member, hence free release for every D label. Comparing the original marked ranks k with ranks k+h in P−D is exactly the combined operation above in exterior coordinates. The common reinsertion rank map preserves joint relative-coordinate likelihood ratios. This generalizes the one-step comparison of a minimum pair after ideal deletion, but it does not prove the unrestricted CPC for varying independent spacings.

`node combined-deletion-shift-mlr-replay.cjs`: 3,153 feasible paired fixtures, 2,694 with multiple deletions, 2,197 with a nonzero left translation; 1,477,040 joint comparisons (537,260 strict), 10,589 positive RHS paths and 27,198 intermediate mixed assignments. All pass.

## 8. Assumptions are necessary

Neither hypothesis on the deleted label is merely a proof artifact, even for three elements.

- Nonminimal deletion: let Q have relation a<x and an isolated b, all windows free. In Q, a is first in two of three extensions. Delete maximal x: a is first in one of two, so its first-rank CDF DECREASES from 2/3 to 1/2. This violates stochastic deletion monotonicity.
- Non-release-one deletion: let Q be the three-element antichain {x,y,z}, x released at 2, y deadline 2, z free. Its legal words are yxz, yzx, zyx. Thus y first has probability 2/3. Delete x, retain same windows: yz and zy, first y probability 1/2. Again violates monotonicity. Upper deadlines themselves are allowed by the theorem; it is the deleted label's late release that breaks it.

## 9. Exact replay

`node general-window-deletion-replay.cjs`: 8,836 paired feasible random fixtures (orders 2–8, arbitrary deadlines, deleted minimum release1), 1,002,965 constructive starts and 4,326,345 hole moves, 1,850,500 nested pairs and 11,399,264 local swap-index checks, 8,424 separate exact uniform-marginal max-flows; 214 large pair-products skipped in local budget. 378,805 rank cross-products (125,216 strict), zero violations.

`node deletion-joint-mlr-replay.cjs`: 7,074 feasible paired fixtures, 3,526,731 joint comparable-vector cross-products (2,489,002 strict); 460,616 positive-RHS paths, 1,612,472 intermediate assignments, all feasible and all inequalities passed.

The proof uses the earlier independently reviewed Hall, block and ratio results; the new extensions remain written, not full Lean certification or unrestricted balance/CPC. Three-element counterexamples in Section 8 are kernel-checked in WindowDeletionBarriers.lean by finite permutation enumeration with no axioms; the theorem is not fully formalized.

Independent proof review at 87f47a36 (Quagmire): tight blocks, conditional marginal MLR, and Hall path passed; flagged two places in the multi-ideal argument that would require care with strict depth propagation. The theorem uses weak propagation explicitly, under which the remaining ideal releases stay 1, as clarified above. Independent Python replay: 16,362 feasible multi-ideal fixtures, no intermediate infeasibility (including pinned marks), 164,311 marginal and 279,659 joint cross-products, zero exchange or inequality failures. Combined shift was an additional extension after that review. No full Lean or unrestricted CPC claim.

Second independent review at 87f47a36 clarified that weak propagation is the necessary common-window convention and passed all four audited sections. 2,381 feasible fixtures, 25,175 intermediate spaces along every linear extension of D, 25,064 CDF and 54,115 marginal LR checks, 281,543 joint products and 89,532 pinned feasibility checks, zero failures. Independently confirmed the seven-label conditional-middle CPC barrier. Fixed-pin movement clarified above.
