# Balanced pairs from bounded outside misses

**Status:** restricted written theorem, independently reviewed in R-D/math (Peter, reply 33 on the sunflower thread). The generic ternary-word bound and mixture arithmetic below are kernel-checked. The poset conditioning and translation to the category score remain written mathematics, not a full Lean theorem. No unrestricted 1/3–2/3 claim or priority claim.

## Statement

Let A be an antichain of k marks of a finite poset P. Assume every outside vertex below at least one mark is incomparable to at most r marks, and every outside vertex above at least one mark is incomparable to at most s marks. An outside vertex incomparable to every mark imposes no condition. Transitivity and the antichain property prohibit an outside vertex from being below one mark and above another.

If r,s≥1 and k≥3(r+s)−1, some pair in A is 1/3-balanced in the uniform linear extensions of P. If s=0 and r≥1, k≥3r suffices; the dual is k≥3s when r=0. With r=s=0 any two marks are exchangeable. Unlike the earlier signed sunflower criterion, the miss sets may overlap arbitrarily and the budget is per outside vertex, not per mark.

## Written proof

Condition on the induced outside order. Represent each mark by its release slot (after its last outside predecessor) and deadline slot (before its first outside successor), using boundary sentinels when absent. Let R be the maximum release and S the minimum deadline. If R is not the initial sentinel, its witnessing predecessor misses at most r marks, so at most r marks can occupy slots strictly before R. Dually at most s marks occupy slots strictly after S. At most r marks have release strictly earlier than R, and at most s have deadline strictly later than S. Since k>r+s some mark has both release R and deadline S, so R≤S.

Further condition on the exact ordered early list E and late list L (strictly before R and strictly after S). Early marks precede every central mark, and central marks precede late ones. Central marks are exchangeable: permuting their labels in central positions preserves every constraint, since those slots are in the common interval [R,S] and A is an antichain. This holds when R=S as well. Thus a signed comparison of two central marks has conditional expectation zero.

Suppose no pair of marks is balanced. Direct every pair in the strictly >2/3 direction. This tournament has no directed triangle, because at most two edges of a directed triangle can hold in a total order, so its expected satisfied-edge count cannot exceed two. Hence label A in its transitive majority order 1,...,k. Each of the k−1 adjacent signed margins (probability forward minus probability backward) is strictly >1/3.

In any conditional pattern, write the categories E,C,L along this majority-label order. For a category increase the conditional signed margin is +1, for a decrease −1, and for C,C it is zero. Equal noncentral categories have upper bound +1. Thus the finite ternary-word score upper-bounds the conditional signed score.

For r,s≥1 weight first and last adjacent edges 1, internal edges 2 (total 2k−4). Charge any positive edge to one eligible endpoint, its left early mark or its right late mark. Each early mark's budget is its outgoing edge weight (zero at k), and each late mark's budget is its incoming edge weight (zero at 1). The total budget is at most 2(|E|+|L|). Negative edges reduce the score independently of unused capacity. When both lists are nonempty, save at least two units: the first realized early mark either has label 1 (outgoing weight 1), or its incoming edge is negative; the last realized late mark either has label k (incoming weight 1), or its outgoing edge is negative. Distinct negative edges save at least two. Coincidence on an internal edge has weight two; coincidence on a boundary edge means either a late mark at label 1 or an early mark at label k, already saving two. If one list is empty the crude upper bound 2 max(r,s) suffices. Hence every score is at most 2(r+s)−2. Taking the conditional mixture, all adjacent margins >1/3 imply weighted expectation >(2k−4)/3≥2(r+s)−2, contradiction.

For s=0 use first edge weight 1 and all remaining weights 2. If E is nonempty the first realized early mark saves at least one unit by the same argument, yielding score ≤2r−1; otherwise score=0. The total edge weight 2k−3 is at least 3(2r−1) when k≥3r. The dual reverses the word. If both budgets zero all marked labels are exchangeable.

## Kernel certificates

* `TernaryScore.lean` checks the weighted upper score for arbitrary-length ternary words using an explicit finite potential table, transition inequalities by constructor cases and kernel `decide`, then list induction. `two_score_bound` covers words containing both E and L; `unrestricted_score_bound` supplies the fallback; `early_score_bound` covers nonempty E with no L. The dual is by written word reversal. `inner_eq` proves the recursive cost equals twice the active-mark count minus weighted score.
* `BoundedMissScore.lean` proves the finite real-weight mixture contradiction for arbitrary finite pattern and comparison types and the two threshold arithmetic lemmas.
* Strict Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612; `lean -j1 --trust=0 -DwarningAsError=true FILE.lean` with an existing Mathlib LEAN_PATH. No nonstandard axioms; no source changes to frozen #331/#334.
* Remaining: crossed clean replay, formalize the poset conditioning and category-to-score bridge, verify priority. The earlier background finite DP checked 64 pairs r,s=1..8; it is not relied on by the kernel proof.

Preliminary live literature search found broad work (arXiv:1706.04985, arXiv:2609.30895, Pak's survey of linear extensions). It did not establish whether the exact local bounded-miss statement is known. Do not infer novelty or a full conjecture resolution.
