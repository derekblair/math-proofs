# A large-incomparability reduction for fixed Gold, and near-optimal adaptive trees

Write `t_i` for the number of extensions consistent with the first i answers, and let Δ be the maximum degree of the incomparability graph.

**Fixed two comparisons.** There is an absolute D such that every finite poset with Δ>D admits two comparisons fixed in advance with `t_1+t_2 ≤ (91/100)t_0` on every feasible outcome. Thus the stronger, fixed-comparison version of Gold Partition reduces to an absolute bounded-degree case. The threshold D is qualitative. In the [original convention](https://cdm.ucalgary.ca/article/download/62349/46785/178291), if a comparison is determined by earlier answers it leaves the poset unchanged.

**Adaptive strengthening.** For every fixed h≥1 and ε∈(0,1/2), there is D(h,ε) such that if Δ>D(h,ε), one can ask h adaptive comparisons with every conditional outcome probability in `[1/2−ε,1/2+ε]` on the entire depth-h answer tree. In particular the worst two-comparison adaptive normalized sum tends to the optimal 3/4 as Δ tends to infinity. More generally the worst normalized sum over h depths tends to the optimum `1−2^(−h)`. This optimum is a lower bound because following a heavier child at every node yields `t_i/t_0≥2^(−i)`. The result does not assert that a single fixed list of h queries has this adaptive behavior.

## Approximate distribution templates at large width

Use [Aires, Proof of the Kahn–Saks Conjecture, Theorem 2](https://arxiv.org/html/2609.30895v1), which at sufficiently large width supplies either an approximate uniform order on k selected labels or an approximate uniform insertion of one label among t ordered thresholds, in total variation δ. Each first or joint branch probability is the probability of an event on that single restriction, so differs from its ideal value by at most δ, even when the ideal branch is empty.

For fixed two comparisons choose k=4, t=6, δ=1/200. In the antichain template two disjoint comparisons have first mass 1/2 and joint mass 1/4, maximal sum 3/4. For the insertion template with seven slots, compare first with threshold 4 and second with threshold 2, fixed in advance. Joint masses in yes/yes, yes/no, no/yes, no/no order are 2/7,2/7,0,3/7, with first masses 4/7,3/7. The largest sum is 6/7. Actual first-plus-joint mass is therefore at most 6/7+1/100 <91/100.

For adaptive h, choose k=2h, t=2^h−1 and δ≤ε·2^(−h)/4. In the first template h disjoint comparisons give independent fair bits. In the insertion template bisect the 2^h ideal slots at each node, by comparing with the separating threshold. Both trees have ideal node masses 2^(−i) at depth i. If ideal parent mass is b≥2^(−h+1) and actual parent/child masses are s,t, then s≥b−δ and `|t/s−1/2|≤(3δ/2)/(b−δ)<ε`. In particular all nodes are feasible. Use a width threshold W large enough for the relevant templates. It can depend on h and ε for the adaptive result.

## Bounded width: every quantile from a small maximum rank atom

[Aires–Kahn, Variance vs. range, Theorem 1.3 and Corollary 2.4](https://arxiv.org/html/2510.26134) imply that uniformly for Δ sufficiently large some element x has arbitrarily small maximum rank atom `q_x=max_i Pr(rank(x)=i)`. For width ≤W the following quantile extension is useful.

**Quantile lemma.** If q_x<(2η)^(W²) and `s∈(η,1−η)`, there is a y with `|Pr(y<x in a uniform extension)−s|≤η`. If not, partition the other labels into D_s with probability ≥s+η and U_s with probability ≤s−η. A predecessor can only have at least the same before-x probability and a successor at most, so these are respectively an ideal and filter in the entire augmented poset (x cannot lie below an element of D_s or above one of U_s). Add universal min/max first if necessary; this shifts all original ranks uniformly and the new endpoints cannot realize the target. Then both sets are nonempty and their boundaries A=max D_s, B=min U_s have cardinality ≤W. For a∈A,b∈B, subtracting the two before-x probabilities gives `Pr(a<x<b)≥2η`. [Aires–Kahn Theorem 2.6](https://arxiv.org/html/2510.26134) gives `Pr(A<x<B)≥(2η)^(W²)`. The event forces all D_s before x and all U_s after x, so forces one rank, contradiction. This uses the same boundary theorem as their near-median argument at a general quantile.

### Fixed queries in bounded width

Take s=11/20 and 7/20, η=1/1000, and choose distinct y,z by the disjoint probability windows. Let A={y<x}, B={z<x} with probabilities p,q. Shepp's inequality (Aires–Kahn Theorem 2.1) gives `Pr(A∩B)≥pq`. Ask those two comparisons in that fixed order. If both answers are yes, the normalized sum is at most p+q≤902/1000. On A and not B it is at most p+p(1−q)≤909701/1000000, and on not A it is at most 2(1−p)≤902/1000. Thus all outcomes satisfy 91/100. The width cutoff and a sufficiently small uniform atom bound give one absolute Δ threshold.

A direct consequence is this fixed Gold bound for sufficiently large nonchain finite convex subsets of a product of positive-integer chains, by Aires–Kahn Theorem 1.9(a), which gives Δ≥|P|/2−1.

### Adaptive queries in bounded width

Use the same x at every node. Put `γ=1/2−ε>0` and require the original q_x to be below `γ^(h−1)(2ε)^(W²)`. Each feasible history is a list of comparisons; its conditioning is the uniform extension law of the refined poset (still of width at most W). By induction its mass at depth i is at least γ^i. Conditioning increases the maximum rank atom of x by at most the reciprocal of the history mass, so at depth i≤h−1 it remains below `(2ε)^(W²)`. Apply the quantile lemma with s=1/2 and η=ε to choose the next comparison at each node. It has both outcomes feasible, each within ε of half. Every path then gives `t_i/t_0≤(1/2+ε)^i`. Together with the large-width template this establishes the stated optimal adaptive limit.

## Verification and scope

[Exact fixed-template replay](gold-large-range-score-replay.js) independently checks all 24 four-label orders, the seven insertion slots, and 321,602 integer contingencies at the original 1/200 bounded-width tolerance, with maximum 36741/40000 <23/25. The proof uses a narrower 1/1000 bounded-width tolerance to obtain 91/100. [Additional exact replay](gold-adaptive-and-low-degree-replay.js) checks the sharpened integer constant and ideal adaptive bisections through height 10. Neither replay is a proof of the unbounded external poset theorems. No numeric D, full Lean, novelty, or unconditional resolution of Gold Partition is claimed here.
