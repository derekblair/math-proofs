# Integrated-tail dominance for two minimal elements

Partial progress on the finite-poset 1/3–2/3 conjecture, Dec 6, 2026. This is an all-threshold strengthening of the second-moment inequality in [VarianceFacetOdds.md](VarianceFacetOdds.md), not a solution to the conjecture. Written proof and exact replay; the order-polytope/FKG steps are not end-to-end Lean formalized. No priority claim.

## Theorem

Let v,u be distinct minima of a finite poset P, Q=P−{v,u}, and sample z uniformly from the order polytope of Q (coordinates weakly increasing along the order). Write a,b for the smallest coordinate among the successors of v,u respectively (1 if the successor set is empty), c=min(a,b), d=b−c, F=E[b], M=E[c]. Then, for every t≥0,

    F E[(d−t)_+] ≤ (F−M) E[(b−t)_+].

Thus the normalized integrated survival function of d is dominated by that of b whenever E[d]>0. More generally for any nonnegative nondecreasing integrable function φ on [0,1],

    F E[∫_0^d φ(y)dy] ≤ (F−M) E[∫_0^b φ(y)dy].

In particular F E[d^p] ≤ (F−M) E[b^p] for every real p≥1. The t=0 equality is automatic. The p=2 case is precisely the second-moment refinement, since ∫_0^c(b−s)ds=(b²−d²)/2.

## Exact finite-grid proof

Use weak order maps z:Q→{0,…,q}. Take a,b,c,d as above with empty cap q, and H(s)=#{z:b≥s}, J(s)=#{z:c≥s}. Let f_q=∑H(s), C_q=∑J(s). For each s with H(s)>0 define R(s)=J(s)/H(s) and m(s)=E[φ(b−s)|b≥s], where now φ is any nonnegative nondecreasing function on {0,…,q}.

Inside the uniformly weighted distributive lattice of order maps with b≥s, the event a≥s and the function φ(b−s) are increasing, so the FKG inequality implies

    ∑_{z:c≥s} φ(b−s) ≥ J(s)m(s).

Both R(s) and m(s) are nonincreasing. Here is the explicit conditional-box argument suggested by Quagmire's independent review of the predecessor theorem at 94e069ff. For s≤r shift every coordinate by −s or −r; the two conditional spaces are isotone maps into [−s,q−s] and [−r,q−r] with all successors of u constrained ≥0. In the common enclosing box [−r,q−s], impose that same successor constraint. This is a sublattice (closed under pointwise minimum and maximum); its uniform measure satisfies FKG. The first smaller box is obtained by conditioning on the increasing event all coordinates ≥−s, the second on the decreasing event all coordinates ≤q−r. Consequently the expectation of each increasing function in the first box dominates that in the second. For R, use the increasing event all successors of v ≥0. For m, use the increasing function φ of the shifted cap; if u has no successors, the cap is the upper bound itself (q−s or q−r), and the conclusion follows directly. For v with no successors R=1. This is also the common-box argument independently returned by interactive Gemini 4 Neon XHigh for the public generic box-monotonicity question.

By weighted Chebyshev (the weighted finite-list cross-product lemma already checked in VarianceFacetOdds.lean),

    f_q ∑_z ∑_{s=0}^{c} φ(b−s)
      ≥ f_q ∑_s H(s)R(s)m(s)
      ≥ C_q ∑_s H(s)m(s)
      = C_q ∑_z ∑_{s=0}^{b} φ(b−s).

Subtract the left inner sum from the full inner sum: ∑_{s=c+1}^{b} φ(b−s)=∑_{j=0}^{d−1} φ(j) (empty if d=0). In particular for φ(j)=1_{j≥ℓ}, ℓ≥0 integer, this proves the exact integer inequality

    f_q ∑_z (d−ℓ)_+ ≤ (f_q−C_q) ∑_z (b−ℓ+1)_+.

Take ℓ=floor(qt) and divide caps by q. Normalized grid sums converge to uniform order-polytope integrals by ordinary Riemann integration (the polytope has nonempty interior; dimension zero is the trivial one-point case). Each grid sum scales as q^(|Q|+1), each cross-product as q^(2|Q|+2). Dividing by the latter gives the stated dominance. For bounded nondecreasing φ, write ∫_0^x φ(y)dy = φ(0+) x + ∫_(0,1] (x−t)_+ dφ(t). The constant part gives equality by F E[d]=(F−M) E[b]; the Stieltjes integral is nonnegative-weighted, so the stop-loss inequalities imply the general claim. Truncation and monotone convergence cover unbounded nonnegative φ.

## All-clone extension-count corollary

Let f=e(P−v), C=e(P/(v=u)), A_r=e(Q with v and r labelled incomparable clones of u, each above v and each retaining u's original successors), h_{r+1}=e(Q with r+1 labelled incomparable clones of u). In A_r, v retains its original successors. Then for every integer r≥1,

    (r+1) f A_r ≥ C h_{r+1}.

Indeed, on the order polytope of Q, the volume of the fibers counted by A_r is E[∫_0^c (b−s)^r ds]; by the theorem this is at least (M/F) E[b^{r+1}]/(r+1). The fiber for h_{r+1} is E[b^{r+1}], and M/F=C/f because the two one-coordinate extensions have equal size. Both posets counted by A_r and h_{r+1} have n+r−1 elements, so the factorial scaling cancels. Equality occurs for a two-element antichain. The hierarchy is not claimed to settle the unrestricted conjecture; the first unresolved task is to exploit these additional tail constraints together with the reverse-direction odds bound.

## Exact replay and review scope

Run `node integrated-tail-replay.cjs`. Deterministic exact integer linear-extension DP checks r=1..4 on 400 random DAG fixtures: 7,456 ordered-minimum/clone tests, 2,572 strict. Separate 280 random fixtures give 806 ordered-minimum grid instances, 175,532 literal exterior maps and 3,646 exact stop-loss inequalities, all passing. Exact DP operates on labelled elements, including repeated clones. No use of an untrusted numerical solver, no floating proof decisions.

Quagmire independently reviewed the original second-moment case and the conditional-box argument, checking 3,455 random min-pair instances in one replay, 3,446 in another and 1,335 literal-grid instances; no violation reported. That is review of the predecessor proof, not independent review of this all-threshold extension. Lean checked the predecessor weighted-list inequality and arithmetic only. At head 84e0b72d Quagmire separately reviewed this extension and independently checked 2,784 labelled-clone DP instances (780 strict), no violation. The full conjecture, general Lean proof and literature priority remain open. See [RankTailFrontier.md](RankTailFrontier.md) for the discrete rank formulation and exact barrier to naive coefficient extraction.
