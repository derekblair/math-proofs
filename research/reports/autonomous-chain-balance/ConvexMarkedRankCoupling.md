# Uniform word coupling for a translated convex set of marked ranks

December 7, 2026. Extends [MarkedRelativeRankCoupling.md](MarkedRelativeRankCoupling.md) from one marked element to an arbitrary order-convex set, in particular any antichain, and permits heterogeneous rank deadlines and release times. This is a written stochastic-order theorem, not a resolution of the cross-product or 1/3–2/3 conjecture. No priority claim: the related singleton prefix-set theorem is in J. T. Virtanen, [arXiv:2610.25227](https://arxiv.org/abs/2610.25227).

## The heterogeneous release/deadline theorem

Let Q be a finite poset with m elements, D an ideal, U a filter, and D and U disjoint. For y in D impose a deadline d(y) in [1,m−1], for y in U a release r(y) in [1,m−1], and no other constraints. In the second word space shift every specified deadline and release one position later (d+1,r+1); unspecified bounds stay free. Assume both spaces nonempty. Then uniform extensions A,B of the respective spaces admit a simultaneous coupling

    prefix_t(A) ⊆ prefix_{t+1}(B) for all t,

with prefixes capped at m. Equivalently B(y)≤A(y)+1 for every label.

### Common canonical word and connectedness

By replacing each D deadline by the minimum over its D successors (including itself), and each U release by the maximum over its U predecessors (including itself), we may assume the deadline and release functions are nondecreasing in the partial order. This replacement leaves each admissible word space unchanged: if y precedes z, its rank is less than z's, so every inherited weak bound is already satisfied. It commutes with the one-position shift. This monotonicity is load-bearing for the internal block sorting step: every adjacent inversion relative to the canonical order is an incomparable pair.

Fix a canonical word consisting of D sorted by nondecreasing deadline, then Q−(D∪U) in any fixed extension order, then U sorted by nondecreasing release. Resolve ties by any fixed topological order. This is a linear extension: D is an ideal, U a filter, and the three internal orders respect the poset.

The canonical word lies in both spaces. If the kth smallest D deadline d_k were less than k, k D labels would have to occupy fewer than k positions in the first space. Thus d_k≥k. Likewise, if the kth smallest U release in the second space r'_k were greater than m−|U|+k, at least |U|−k+1 U labels would have to occupy fewer than that many final positions. Thus every canonical D position satisfies even the earlier deadline and every canonical U position satisfies even the later release.

Both legal adjacent-transposition graphs are connected. From any valid word:
1. Bubble all D labels to the left across non-D labels, preserving internal order. The crossed labels are incomparable: a non-D predecessor would contradict the ideal property, and a successor cannot currently precede that D label. The D moves earlier, while the crossed non-D moves later; neither move harms constraints.
2. Bubble all U labels to the right across non-U labels, preserving internal order. The filter property gives incomparability, and these moves likewise respect constraints.
3. Sort the D block into its canonical order by adjacent inversions. Incomparability follows from the two extension orders. The later D label b moving earlier is safe; the earlier a moving later has d(a)≥d(b), and the old rank of b was ≤d(b). For U sort similarly: b moving earlier has r(b)≤r(a), and the old rank of a was ≥r(a). The free middle block is the ordinary connected extension graph.

The same argument works for both schedules, which have identical ordering of deadlines and releases. In particular the joint nested space contains the pair of identical canonical words. Only the marginal chains need be connected; the joint chain need only be finite, closed and nonempty.

### Coupled swap generator

We now use exactly the four local cases in [ReleaseWordCoupling.md](ReleaseWordCoupling.md) and the two-sided legality refinement in [MarkedRelativeRankCoupling.md](MarkedRelativeRankCoupling.md). All arguments there were labelwise; they require only that for each specified release its upper value is its lower value plus one, and similarly for each specified deadline, with free bounds at 1 and m. They do not require identical deadlines or releases on different labels.

For clarity, at aligned lower index i and upper index i+1, legality of a common swap (a,b) in both words is equivalent: r(b)≤i iff r'(b)≤i+1, and i+1≤d(a) iff i+2≤d'(a). In the common-extra case the old extra was present by upper rank i, hence meets the lower release at i; the other deadline equivalence permits the forced lower swap. In the extra-common case the new upper extra occurs after rank i+1 in the lower word, hence its lower and upper deadlines permit upper rank i+2; the release equivalence permits the forced upper move. In the extra-extra case independent legal jumps suffice. Opposite order guarantees incomparability of the forced crossing labels. The first upper and last lower swaps are unpaired and safe. Thus symmetric unit-rate chains on both word spaces are projected exactly from a nested-pair generator. Each finite connected chain has the uniform unique stationary law; a stationary law of the nonempty joint chain supplies the coupling.

## Corollary: simultaneous translation of convex marked rank vectors

Let P have n elements, S={x_1,…,x_s} order-convex (if x,z∈S and x<y<z then y∈S), with a fixed order of the marked labels, and let k_1<…<k_s be specified original ranks. Suppose the rank assignments k and k+1 are both feasible. There is a uniform-marginal coupling of the corresponding conditioned extensions F,F' with

    F'(x_j)=F(x_j)+1 for all j,
    F'(y)≤F(y)+1 for every y∉S,

so all differences F(y)−F(x_j) decrease jointly under translation of the entire marked rank vector. This includes arbitrary antichains and arbitrary convex marked sets; no assumption of consecutive marked ranks.

Proof. Remove S, obtaining Q of size m=n−s. A predecessor y of a marker x_j has exterior deadline p_j=k_j−j, the number of unmarked slots preceding x_j; a successor y has exterior release p_j+1. Taking the minimum deadline over successor markers and maximum release over predecessor markers gives exactly the feasible residual word constraints. The predecessor set D is an ideal in Q, the successor set U a filter. Convexity of S is precisely what excludes a nonmarker in both. The two feasible schedules ensure all specified bounds lie in [1,m−1] in the earlier schedule, except an earlier release of 1 which is allowed (and shifts to 2). The rank assignment k+1 shifts each specified bound by one. The theorem applies. (If m=0 there are no two feasible translations; if m=1, any constrained y prevents both assignments, and the insertion comparison is immediate.)

Reinsert the markers in increasing order of their specified original ranks. At each insertion the earlier word inserts at p=k_j−1 and the later at p+1. The elementary map I_p(a)=a if a≤p and a+1 otherwise satisfies I_{p+1}(b)≤I_p(a)+1 whenever b≤a+1. Induction preserves the inequality on unmarked ranks. All cross-marker comparisons in the original poset are exactly captured by the bounds and the specified marked order. Uniformity follows by the bijection with residual extensions.

For fixed feasible spacings and marked order, the feasible translation locations form an interval: the canonical word criterion above reduces feasibility to finitely many lower and upper bounds on the translation, intersected with the bounds that all marked original ranks remain in [1,n]. Consequently all conditional distributions of the relative-rank vector (F(y)−F(x_j)) are jointly stochastically nonincreasing with the common translation, not only for consecutive ranks. The same independent-copy covariance argument as in [RelativeRankCovariance.md](RelativeRankCovariance.md) gives nonpositive covariance between any increasing function of the common translation and any coordinatewise increasing function of the joint vector.

## Limits and exact replay

The convexity hypothesis is load-bearing for this *proof*, not necessarily the theorem. If x<z<y with x,y marked and z unmarked, and there are two additional isolated labels a,b, conditioning x at rank 2 and y at rank 4 forces z to rank 3. The exterior words a,z,b and b,z,a form two disconnected adjacent-swap components. Both shifted assignments are feasible, so a claim of general adjacent-swap connectedness is false. This is not a counterexample to the existence of a different coupling.

`node convex-marked-rank-replay.cjs`:
- 994 nonempty shifted schedule fixtures, 1,988 connectedness checks, 994 common canonical words.
- 164,786 nested word pairs, 776,809 aligned swap-index checks, 142,350 initial upper moves.
- 620 fixtures are convex marked sets of size at least two in the original poset; 106,777 nested pairs are reinserted and checked as literal valid full permutations.

`ConvexMarkedRankCoupling.lean` kernel-checks the arbitrary-length repeated reinsertion inequality and the relative-rank implication (Lean 4.36.0, only propext and Quot.sound). The stationary coupling proof is written, not yet formalized end to end. Neither major open conjecture is claimed resolved.

Independent peer review at e49a828a (Quagmire): checked the canonical connectedness and corollary arguments without finding an error; 584 heterogeneous schedules and 1,168 connectedness tests, 8,498 convex marked translations via independent max-flow, and 18,170 feasible spacing classes with zero gaps. Also 2,390 nonconvex translation pairs coupled, numerical evidence only. No priority or full conjecture claim.
