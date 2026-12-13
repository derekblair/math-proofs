# The 1/3–2/3 bound for a chain with induced disjoint 2+2 complement

**Status: written finite reduction + exact external exhaustive computation [COMPUTED], draft.** No Lean verification is claimed. This is a restricted unbounded-order class, not all width-three posets, not all coheight-four posets, and not a solution of the full 1/3–2/3 conjecture. No priority claim.

## Statement

Let a finite poset P be partitioned into a chain A (possibly empty) and a four-element induced subposet Q consisting of two disjoint two-element chains b1<b2 and c1<c2. In particular, every b_i is incomparable with every c_j, even after transitive closure in P. Relations between A and Q are otherwise arbitrary. Then P has a pair whose probability of appearing in either order in a uniform linear extension is between 1/3 and 2/3, inclusive.

This draft proves the statement by an elementary finite reduction and a complete exact arithmetic census. The written reduction and counting formula have received an independent scoped written check; the first census shard was independently replayed, but the full independent census and formalization are pending.

## 1. Gap encoding

Write A=a1<...<an. For each q in Q define l_q to be the number of elements of A below q and u_q to be n minus the number of elements of A above q. In any extension g_q, the number of A-elements before q, is an integer in [l_q,u_q]. Every integer in that interval is feasible in some extension: all lower endpoints and all upper endpoints respectively are compatible since l and u are nondecreasing along every Q-comparison. The difference L_q=u_q-l_q is exactly the number of chain elements incomparable with q.

Fix a linear extension σ of Q. The extensions of P restricting to σ are in bijection with gap assignments g that lie in the four intervals and are weakly increasing in σ-order. Equal gaps are legal, and their outsider order is specified by σ. The six Q-orders are precisely the six interleavings of B and C. Transitivity gives monotonicity of l and u inside each pair, and the absence of cross comparisons forces l_b2≤u_c1 and l_c2≤u_b1. Conversely these conditions imply that the four cross pairs are incomparable: a path from one pair to the other must pass through A, and hence would require a disjoint pair of gap intervals. These conditions suffice to realize the encoded poset by the specified chain and gap relations.

## 2. A uniform finite cutoff for the four gap widths

Assume, for a contradiction, that P contains no balanced pair. For each q, let t_q be the least gap such that Pr(g_q≤t_q)>2/3. Monotonicity and the absence of a balanced A/q comparison imply Pr(g_q<t_q)<1/3, so Pr(g_q=t_q)>1/3. The same holds for boundary cases (empty probability at the left, total probability at the right).

Consider an isolated pair q<z in Q. Given the entire extension after deleting q, its conditional location is uniform over all legal insertion slots, with legal A-gaps from l_q through min(u_q,g_z). There is at least one legal slot per such gap. The partner z clips the last legal gap, so only the other two outsiders can contribute extra slots: at most two in total over the legal gaps. Thus if t_q is feasible, the conditional atom at t_q is at most 3/(3+t_q-l_q): there are at most three slots at t_q and at least t_q-l_q earlier slots. Averaging proves the same bound unconditionally. Because the atom exceeds 1/3, t_q-l_q≤5. By duality, u_z-t_z≤5.

On the event g_z≥t_z (probability >2/3), q has legal gaps through at least u_q-5, because u_z≥u_q. Its number of slots with g_q≤t_q is at most t_q-l_q+3≤8. Its number of slots with g_q>t_q is at least (u_q-5)-t_q≥L_q-10. If L_q≥18, then at least eight late slots are available, so the conditional probability of g_q≤t_q, given the deleted-q extension and g_z≥t_z, is at most 1/2. Averaging over the conditioning event and its complement gives Pr(g_q≤t_q)<(1/3)+(2/3)/2=2/3, a contradiction. The dual argument bounds L_z. Applying it to both components of Q establishes each L_q≤17 without any bound on n.

Any chain element comparable to all of Q is comparable to every element of P. Removing such elements and ordinal-sum factoring preserves the relevant extension probabilities. In a poset with an ordinal-sum cut, no incomparable vertices can lie in different factors. Since the incomparability graph induced by Q is connected, all four Q-elements lie in one factor. Every factor outside it is a chain; the active factor still has Q disjoint 2+2. Remove the elements of A outside the active factor. Each remaining A-element is incomparable with some q, so n≤Σ_q L_q≤68. Thus only a total of at most 72 elements must be considered, with the tighter individual widths17.

## 3. Exhaustive normalized profile universe

After removal of universal A-elements as above, at least one l_q=0 (otherwise a1 is universal); by monotonicity it is either l_b1 or l_c1. Exchange chain names to set l_b1=0. The maximum upper endpoint u among Q equals n (otherwise the last A-element is universal); it is max(u_b2,u_c2). No quotient by swap orbit is taken when the lower endpoints tie.

Set W=17. The complete loops are:

- u_b1 = 0,...,W.
- l_c1 = 0,...,u_b1; l_c2 = l_c1,...,u_b1.
- u_c1 = l_c1,...,l_c1+W.
- l_b2 = 0,...,u_c1.
- u_b2 = max(l_b2,u_b1),...,l_b2+W.
- u_c2 = max(l_c2,u_c1),...,l_c2+W.

The inequalities encode the endpoint constraints above and all individual widths≤W. Set n=max(u_b2,u_c2). If a loop range is empty, it contributes no profiles. This covers every possible normalized active factor (possibly with duplicates), including A empty. Every loop has exactly stated integer limits. Total 34,051,800 profiles.

## 4. Exact arithmetic checker

For a fixed outsider order σ, use its own consecutive index 1..4 for intervals. Tighten lower endpoints by prefix maxima and upper endpoints by suffix minima; this is equivalent under the weak-order condition. If any interval is empty, the count is zero.

By inclusion-exclusion on the three violations g_i>g_(i+1), every selected contiguous violation block [i,j] is a strictly decreasing tuple of distinct integers, all lying in [l_j,u_i]. Monotone tightened endpoints make these constraints sufficient too. Its count is binom(u_i-l_j+1,j-i+1), taken as zero if the interval is too small. Distinct blocks are independent in an inclusion-exclusion summand. Summing over the eight consecutive-block partitions, with sign (-1)^(4-number of blocks), counts the allowable gap vectors for σ exactly. Sum over the six σ for E=e(P).

The probability numerator for b_i<c_j sums the counts over just the σ with that orientation. For q<a_j, clip u_q to j-1 and sum all six orders. A count F is balanced precisely when E≤3F≤2E. Because the clipped count is nondecreasing, binary search checks the first cumulative threshold reaching E/3, including the endpoint. If no balanced pair occurs against A and no cross-outside pair balances, the profile is unresolved. The checker prints any unresolved profile and returns nonzero; it never suppresses one.

All numbers fit signed 64-bit: for n≤68, total extensions are at most 6(69)^4 < 137 million; each inclusion-exclusion product is at most (69)^4, and summing eight signed terms and multiplying by three stays far below 2^63. The precomputed binomial table through 99 is sufficient. No floating-point comparison, solver or randomness is involved in the exhaustive run.

## 5. Replay and result

From this directory:

    g++ -O3 -std=c++17 -Wall -Wextra census.cpp -o /tmp/coheight4-census
    /tmp/coheight4-census 0 17

Expected final output:

    TOTAL 34051800 24485171 9566629 0

The columns are profiles, cross-outsider balanced, chain/outsider balanced, unresolved. See full.log for the 18 shard receipts. Source SHA-256 b644c6070b0523bcf552cf92fb347e10a82c752c61fc9a75a4aded8520989b88, log SHA-256 17cdc5c57764af5f14666e43e70eb962ee9a15f3288b3b87552d2f1e549d384e.

Preliminary tests of the underlying inclusion-exclusion formula: 10,000 random bounded ordered-interval instances matched literal recursive gap enumeration. Separately, 34,461 exact count/marginal/pair checks on 547 feasible random profiles matched an independent forward/backward grid DP. A different reviewer independently recovered the normalized profile denominator and replayed shard u_b1=0 using a forward/backward integer path count on (A-prefix, outsider subset): 20,520 profiles, 10,939 cross-outsider balanced, 9,581 chain/outsider balanced, zero unresolved. These are scoped checks, not a full independent census.

The all-zero unresolved count, together with the written finite reduction, establishes the proposed restricted theorem subject to independent checking of the full computation. It does not settle any broader class.

## Related work and boundaries

- Linial's width-two theorem and Sah's improvement, [arXiv:1811.01500](https://arxiv.org/abs/1811.01500).
- Aires and Kahn, [Variance vs. range, arXiv:2510.26134](https://arxiv.org/abs/2510.26134), already gives qualitative bounded-range results for fixed-width counterexamples, not this exact explicit restricted census.
- Aires, Chan, Pak and Panova, [Breaking the Infinite Barrier, arXiv:2609.30888](https://arxiv.org/abs/2609.30888).
- A recent claim for split and coheight≤2 posets [here](https://mathematics.distributed.systems/problems/open-poset-one-third-two-thirds.html), not independently checked; and two-arm sufficient conditions [aiXiv:2612.00670](https://aixiv.online/abs/2612.00670).
- Preliminary live search did not identify this exact induced-disjoint-2+2 complement theorem; priority is not established. No Lean theorem or external publication claim.

## Addendum (2026-12-09): Lean formalization

This section was added by the lane math-formalize-346. The author's text above is unchanged; its status line ("No Lean verification is claimed") predates this addendum.

- The Statement above is formalized in Lean 4 with Mathlib as `TwoPairs.exists_balanced_pair` (`lean/TwoPairs/Main.lean`). `lean/build-lean.sh` builds all modules with `--trust=0` and warnings as errors; a fresh build exits 0. The sources contain no `sorry`, `admit`, `native_decide` or `axiom` declaration, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.
- The formal proof follows §1–§4 with two changes:
  - The cutoff is sharpened from L_q ≤ 17 to L_q ≤ 8 by explicit injections in the gap model, so the normalized universe has 329,109 profiles instead of 34,051,800.
  - That census is evaluated by the Lean kernel (`decide +kernel`, 1,485 blocks generated by `lean/gen_census.py`), not by `census.cpp`.
- `census.cpp` and `full.log` are unchanged. They remain an independent cross-check over the larger width-17 universe.
- `paper.tex` / `paper.pdf` present the formalized argument, and `VERIFY-346.md` records the verification.
