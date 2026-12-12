# Joint rank likelihood ratios on comparable assignments

December 7, 2026. Extends [RankWindowLikelihoodRatio.md](RankWindowLikelihoodRatio.md) from a single label to pointwise comparison of arbitrary joint marked rank vectors under an absolute domain translation. The underlying single-coordinate MLR and unrestricted shifted-window coupling have passed independent written proof review. This is a joint **coordinatewise comparable-vector** inequality, not an assertion of full multivariate likelihood-ratio order on incomparable vectors or the unrestricted CPC. No priority claim.

## Statement

Let Q be a finite poset with m labels and fixed absolute integer rank windows. Let A and B be the constrained extension spaces on slots [1,m] and [0,m−1], respectively, both nonempty. For any marked subset S and injective integer assignments v=(v_x)_{x∈S}, let A(v),B(v) count extensions realizing those absolute ranks, with zero for infeasible assignments.

Then, for any two assignments u,v satisfying u_x≤v_x for every x∈S,

    A(v) B(u) ≥ A(u) B(v).                  (JMLR)

This includes cases in which incomparable marked labels change relative order between u and v. The theorem compares exactly the two pointwise count ratios, not just marginal or tail probabilities. The proof uses a Hall path lemma and the previously established conditional single-label likelihood-ratio inequality.

## 1. Feasibility by propagated windows

First weakly propagate the base absolute windows (max release over ancestors, min deadline over descendants). For a given marked assignment w, its additional fixed-position constraints can equivalently be propagated as

    r^w_y = max(r_y, max { w_x : x∈S, x≤y }),
    d^w_y = min(d_y, min { w_x : x∈S, y≤x }),

where ≤ is reflexive, the max/min over an empty set adds no bound, and y may itself be marked. For feasible marked assignments these force the marked labels to their singleton slots. They deliberately use weak inequalities; precedence and distinct slots handle the strict order. These are weakly monotone windows along Q. An assignment of all labels to a fixed domain respecting them can be sorted into a linear extension by exchanging inverted comparable labels, as in the Hall lemma of the main coupling theorem. Thus existence reduces to matching.

For any finite consecutive domain J, assume each propagated window meets J. The interval matching criterion is that for every integer interval I⊆J, at most |I| labels have their entire clipped window in I. Necessity is capacity. Sufficiency follows from Hall: the union of a deficient subset decomposes into maximal integer interval components, with every label's window in one component, and at least one component overfull.

Both propagated bound functions r^w and d^w are coordinatewise nondecreasing in w.

## 2. Endpoint support exchange between the domains

Suppose u≤v, A(u)>0 and B(v)>0. We prove both A(v)>0 and B(u)>0.

Every propagated v-window meets A: B(v)>0 gives r^v≤m−1 and r^v≤d^v, while A(u)>0 and d^v≥d^u imply d^v≥1. Likewise every propagated u-window meets B since r^u≤r^v≤m−1 and d^u≥1, with nonempty raw u-windows by A(u)>0.

For A(v), verify the interval criterion from Section 1.
- For a proper prefix I=[1,h] of A, clipped-window containment is exactly deadline d^v≤h. Since d^v≥d^u, the count is at most the corresponding count in A(u), hence at most h.
- For every interval I=[l,h] with l>1, use B(v). A window clipped to A contained in I has r^v≥l, and if h<m has d^v≤h. Its nonempty B-window is therefore contained in I∩B, which has no more slots than I. The count is bounded by feasibility of B(v). (If I∩B is empty there are no such windows.)
- The entire domain A has m slots and m labels.

Thus A(v)>0 by Hall and sorting. Symmetrically, for B(u) the proper suffixes [l,m−1] are bounded by releases r^u≤r^v and B(v), and every interval ending before m−1 is bounded by A(u) after intersecting A. The entire B domain is automatic. So B(u)>0.

In particular a nonzero right-hand product in (JMLR) forces BOTH assignments into the common support.

## 3. Monotone one-mark path within the common support

For a fixed domain J, let u≤v be two feasible assignments. We show that the path obtained by replacing coordinates u_x by v_x in DECREASING order of the target slots v_x remains feasible throughout. This statement does not require the relative orders of incomparable marks to agree at the two endpoints.

At an intermediate assignment w, call a marked label moved if its coordinate has already been replaced by its target; the moved labels have larger target slots than all unmoved labels. Because the target slots are distinct and u≤v, no moved label collides with an unmoved one: its target slot is strictly larger than the unmoved label's target, which is at least that label's current slot. The current assignment respects all marked precedence relations: a predecessor's target is smaller than its successor's target, so if the predecessor has moved the successor has moved already; otherwise the predecessor is at its old slot, and moving its successor only later cannot invalidate their precedence. Thus the singleton constraints are well-defined.

For an arbitrary label y, if any of its marked predecessors (including itself when marked) has moved, its maximum propagated release is already the final release r^v_y (every unmoved predecessor's current and target slots are smaller than those of any moved predecessor); every marked successor of y must also have moved, because target slots of comparable marks are ordered. Hence its deadline is d^v_y. If no marked predecessor has moved, its release is r^u_y and its deadline is at least d^u_y. In both cases the propagated w-window meets J, since the relevant endpoint window does. If y has no marked predecessor, use the latter case with base release. If it has no marked successor, its deadline is constant. This proves nonemptiness.

For any interval I=[l,h]⊆J, let D_u,D_w,D_v be the sets of labels whose respective clipped windows lie wholly in I. We claim D_w is contained in at least one of D_u or D_v.

Indeed, any y∈D_w\D_u must have acquired the lower-bound condition through a moved marked predecessor x, with r^w_y≥v_x (the upper-bound condition cannot be newly acquired by moving marks later). The increased maximum must be attained by a moved mark, since unmoved marks contribute their old values. When l is the left domain boundary, D_w∖D_u is empty: the lower condition is automatic and the old deadline is no greater than the mixed deadline. Any z∈D_w\D_v must have retained the upper-bound condition through an unmoved marked successor x', with v_{x'}>h (the lower condition cannot be lost when moves are completed). In this case every marked successor's target exceeds h, since d^v_z>h. When h is the right domain boundary, D_w∖D_v is empty: the upper condition is automatic and final releases are no smaller than mixed releases. If both types exist, moved x has v_x>v_{x'}>h, so r^w_y>h. That contradicts the nonempty w-window of y lying in I. Therefore the two difference sets cannot both be nonempty. When either difference set is empty the claim follows.

It follows that |D_w|≤max(|D_u|,|D_v|)≤|I|. The interval matching criterion gives feasibility, and the monotone-window sorting argument gives a valid extension with all marked ranks fixed. Apply this path separately in A and B (same decreasing target order) whenever u,v lie in their common support. Every intermediate vector then lies in the common support of BOTH domains.

## 4. Multiply single-coordinate MLRs

If the right-hand product A(u)B(v) is zero, (JMLR) is automatic. Otherwise Section 2 puts both assignments in common support and Section 3 gives a monotone path between them using one changed marked coordinate per step.

At each step condition all other marked labels to their common fixed absolute slots. This is just an additional set of identical singleton windows on A and B. The single-label MLR theorem applies to the changing label and its old/new arbitrary ordered slots (not necessarily adjacent). Thus the count ratio A(w)/B(w) is nondecreasing along every step. All denominators are positive by the path lemma. Multiplication proves (JMLR).

### Arbitrarily separated domain translations

The same pointwise inequality holds between any two feasible translated domains of equal length, with A to the right of B, not just adjacent translations. For a positive right-hand product, u and v lie in the shared slot range. The support exchange in Section 2 extends verbatim: use A(u) to bound prefixes of A(v), B(v) to bound all other intervals by intersection with B, and the dual suffix argument for B(u). The nonemptiness of each propagated window in the opposite domain follows because its finite deadline is at least the start of A and its release is at most the end of B. Thus both fixed assignments are feasible at both endpoint domains. For each of the two assignments, the Hall translated-domain support interval theorem from GeneralShiftedWindowCoupling.md ensures feasibility in every intervening domain. Applying the adjacent (JMLR) inequality successively to these same u,v and canceling positive denominators gives the separated-translation inequality, without assuming transitivity of a general multivariate likelihood-ratio relation.

## 5. Consequence for translated marked spacings

Fix any set of marked labels and their rank offsets in an ordinary poset, and vary their common translation by one. Delete them and use the common absolute windows from the general coupling theorem. For any subset of surviving labels, the relative ranks to a chosen marker are the same strictly increasing map g of their exterior absolute ranks in each of the two schedules (RankWindowLikelihoodRatio.md, Section 2).

Consequently (JMLR) also holds for their JOINT relative-rank count vectors when compared coordinatewise. This includes arbitrary order changes of incomparable surviving labels; it is stronger than the previously proved single-coordinate gap MLR. It still does not assert the cross-product inequality for arbitrary changes of two distinct inter-mark spacings, nor imply the unrestricted CPC by a direct summation without additional structure.

## 6. Exact verification

`node joint-rank-mlr-replay.cjs` checks arbitrary marked sets of size 2–4 and literal full words on heterogeneous-window pairs of orders up to 8. Counts are compared as integers; for every positive right-hand product it explicitly checks the endpoint support exchange and each intermediate mixed assignment in the decreasing-target path. 9,866 feasible pairs; 14,961,088 comparable-vector cross-products (11,907,840 strict), including 10,015,548 comparisons with changed marked order. Every one of the 976,890 positive-right-hand-side cases had both endpoints in common support and all 3,565,793 intermediate mixed assignments feasible; zero cross-product failures. JointRankWindowMLR.lean kernel-checks no collision, mixed-window nonemptiness, the opposite-exclusive interval contradiction and endpoint compatibility (Lean 4.36.0, standard propext and Quot.sound only). This is a written Hall and ratio proof; no complete Lean formalization yet.

Separated-domain literal replay `joint-rank-separated-mlr-replay.cjs`: 1,930 feasible pairs with shifts 2–4, 8,530,720 comparable-vector checks, 21,265 positive RHS paths and 71,989 mixed assignments, all passed. The preceding proof, not this finite replay, establishes all separation distances.

Independent proof review at d786a7b5 (Quagmire): Hall endpoint exchange, mixed target-order path, interval containment, and ratio chaining passed. Independent Python replay covered 456 feasible pairs, 1,868,465 comparable-vector cross-products (1,372,451 strict, 771,923 changed-order), zero failures. Clarifications in the mixed-bound and boundary arguments incorporated above. No full Lean certification or unrestricted CPC claim.
