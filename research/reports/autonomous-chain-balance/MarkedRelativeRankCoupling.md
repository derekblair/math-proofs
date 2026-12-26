# A whole-word strengthening of the adjacent marked-rank coupling

December 7, 2026. As a follow-up to [ReleaseWordCoupling.md](ReleaseWordCoupling.md), the same direct adjacent-transposition argument also handles the *upper* rank bounds that arise from conditioning the rank of an arbitrary marked element. This yields a joint stochastic comparison of the relative rank vector, not just the predecessor set. It re-proves the adjacent-prefix-set conclusion of Virtanen's arXiv:2610.25227 by a different local coupling and does not claim to newly solve the already proved Chan–Pak rank inequality. No full 1/3–2/3 resolution or literature priority claim.

## 1. Two-sided single-cut constraints

Let Q have m labels, D an ideal, U a filter with D∩U empty, and p an integer such that both of the following spaces are nonempty:

    E_p = {π linear extension of Q : D⊆prefix_p(π), prefix_p(π)∩U=∅},
    E_{p+1} similarly.

Then there is a uniform-marginal coupling (π,τ) of E_p and E_{p+1} satisfying

    prefix_t(π) ⊆ prefix_{t+1}(τ)  for every t≥0,       (1)

with prefix sizes capped at m. This couples entire words and in particular the two feasible prefix-set laws at p,p+1.

## 2. Valid word graph and a nested starting pair

Give every legal adjacent transposition unit continuous-time rate in each space. Within a single fixed feasible prefix ideal A, all orders of A and its complement are connected by ordinary adjacent swaps, independently. The feasible prefix ideals of size p form a connected exchange graph: for different feasible A,T choose a maximal a of A\T and a minimal b of T\A. They are incomparable and A−a+b is another feasible ideal, decreasing symmetric difference. Neither lies in D or U. To perform this exchange on a word, reorder within the two blocks to put a last in the prefix and b first in the suffix (a maximal, b minimal in the respective blocks), then swap them at the boundary. This preserves the two-sided constraints. Consequently the full valid word graph is connected and symmetric, with uniform unique stationary law. The same reasoning holds for p+1, including singleton blocks.

A nested starting pair exists. Take τ∈E_{p+1}. If D is already contained in its first p labels, use π=τ. Otherwise position p+1 is a D label. Since |D|≤p, the first p labels contain a non-D label a. Choose the last such label in that range; all positions after it through p+1 belong to D. Move a later across this D block by adjacent swaps. Each passed D label is incomparable with a: a cannot be its predecessor because D is an ideal, and it cannot precede a in the poset because it currently follows a in a linear extension. This shifts each D label in the block one rank earlier, and the non-D a to position p+1. U was absent from the entire original first p+1 labels, so the new word is valid at p. Every element in its prefix_t came from original rank ≤t+1, giving (1).

## 3. Local swap coupling with upper bounds

Represent E_p as rank intervals: D labels have upper bound p, U labels lower bound p+1, all other sides of intervals are free (1 or m). E_{p+1} delays the D deadline and the U release by one. As in ReleaseWordCoupling.md, align the lower swap index i with upper index i+1; the initial upper and final lower swaps are unpaired and safe. At every aligned cut, there is a single extra label d in the preceding upper prefix. The four local cases in that report depend only on the two adjacent words and their extra labels. We check that the *new upper rank bounds* do not spoil any forced-legality step.

For common adjacent labels a,b, the lower swap at i is legal precisely when a,b incomparable, b released by i, and a allowed at i+1. The upper at i+1 requires release by i+1 and deadline at least i+2. These conditions are equivalent for the two shifted schedules: D deadlines and U releases both advance one step; free bounds permit all applicable ranks. Therefore Case I remains a matched move.

In Case II (a is common, next lower b=d is the old extra), if the upper swap is legal then a may be moved one step later in the lower word by the corresponding deadline equivalence. The old extra d appeared in the upper by rank i, so it is released by lower rank i, and moving it earlier cannot violate a deadline. As in the preceding report d,a are incomparable by their opposite order. Hence whenever the upper swap requires pairing, the lower one is legal. An unmatched legal lower move is safe.

In Case III (a=d, upper current extra e, next lower b≠e), if the lower swap is legal then b is released early enough for the upper swap by the release equivalence. The label e occurs strictly after position i+1 in the lower word, so its lower deadline permits at least rank i+2, and its upper deadline is no smaller. Moving e to upper rank i+2 is therefore legal, with incomparability again from opposite orders. The compulsory upper swap exists. An unmatched legal upper move is safe.

In Case IV the two legal swaps are individually safe, so use separate unit-rate jumps, never requiring a paired jump. Boundary swaps are safe as before.

Thus the same local generator exactly projects to both symmetric word chains and preserves (1). A stationary joint law exists on the finite nonempty nested state space; the uniqueness of the projected stationary laws proves the theorem.

## 4. Marked-rank corollary

For a general finite poset P and a marked element x, use Q=P−x, D={y:y<x}, U={y:x<y}. Prefix constraints for Q are exactly the condition that x can be inserted at rank p+1. The uniform conditional extensions of P with x at ranks k=p+1 and k+1 correspond bijectively to E_p,E_{p+1}. Coupling their exterior words by (1) and reinserting x gives original extensions F,F' with

    F'(x)=F(x)+1,
    F'(y)≤F(y)+1 for every y simultaneously.

Indeed if y preceded x in the first word, its exterior rank ≤p forces its second exterior rank ≤p+1, so it still precedes x; otherwise adding the marker to the second word enlarges its rank by at most one, which is already included in the first original rank. Therefore

    F'(y)−F'(x) ≤ F(y)−F(x) for every y.

The entire relative-rank vector is nonincreasing in the multivariate usual stochastic order (one simultaneous coupling, so every coordinatewise increasing test function has nonincreasing expectation) as the conditioned rank of x increases. Gluing the adjacent finite couplings gives the stochastic comparison for all feasible ranks. In particular predecessor sets are nested as in Virtanen Theorem 1.2(1); the above relative-rank statement is a stronger simultaneous word-level comparison. We do not assert the cross-product conjecture or an unqualified likelihood-ratio strengthening.

## 5. Exact verification

`node marked-prefix-word-replay.cjs` uses literal permutations and explicit two-sided cut legality; no arbitrary continuation-count approximation. All naturally ordered DAG masks through order four, all disjoint ideal/filter pairs and feasible cuts, plus random fixtures up to order seven:
- 2,837 feasible adjacent-cut fixtures; 5,674 connectedness checks.
- 54,581 nested shifted word pairs, 195,861 swap-index checks and 41,578 unpaired initial upper legal swaps.
- 58,288 paired, 61,104 lower-only, 17,078 upper-only, 21,000 independent-two-move and 38,391 no-move cases.
- Every resulting word valid and every prefix inclusion preserved; no failure.

Local inclusion, shifted release/deadline arithmetic, and the general marked-reinsertion rank inequality are kernel-checked in [ReleaseWordCoupling.lean](ReleaseWordCoupling.lean). The full graph coupling and stationary projection remain written, not fully formalized in Lean. The central 1/3–2/3 conjecture remains open.

Independent review by Quagmire at 457c2641: no error found in the nested start, exchange graph or reinsertion; independent literal permutation/max-flow replay on 4,552 adjacent feasible conditional rank pairs on posets of orders 3–6, zero infeasible. This is an independent agent review and exact finite test, not end-to-end Lean or a novelty claim.
