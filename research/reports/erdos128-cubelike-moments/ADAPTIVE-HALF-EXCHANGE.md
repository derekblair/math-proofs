# Adaptive exchanges around an optimal sparse half

**Scope.** A necessary condition for a half to minimize the induced edge count, with exact small-graph controls. No new general sparse-half bound, Lean verification, or priority claim.

Use the ordered edge bilinear form E. Mark an optimal half A, with mass 1/2, in a weighted graph. Work in the fractional-half problem; for finite graphs of even order, pipage rounding attains an integral optimum. Fix any subsets S of A and T of its complement, with masses u and v. Put g = u·1_T − v·1_S, D = E(1_A,g), and Q = E(g,g). The perturbation 1_A + λg is a fractional half whenever 0 ≤ λ ≤ 1/max(u,v). Expanding its ordered edge cost gives the exact change 2λD + λ²Q. Thus D ≥ 0 and D + λQ/2 ≥ 0 for every allowed λ. In particular λ=2 is always allowed.

For a branch-free stronger step, let z = (1−2u)(1−2v), in [0,1]. Since z ≤ 1−2 max(u,v), the geometric series gives

    λ_L = 2 (1 + z + ... + z^L) ≤ 1/max(u,v).

For u=v=0 the direction is zero and no division is needed. The L=1 constraint is D+(1+z)Q ≥ 0. It is at least as strong as D+Q ≥ 0 when combined with D ≥ 0: if Q is negative the coefficient has increased; if Q is nonnegative both are automatic. D needs three independent sample positions beyond its anchors, Q needs four, and z can be supplied by two more independent probes. Thus the adaptive version can still use order eight with *two* anchors, by taking S and T from the respective marked colors and their root neighborhood profiles. A seven-root color balance equation follows from sampling with replacement: conditional on the seven marked positions, the eighth vertex has each color with probability 1/2.

## Exact separation at order eight

Take the triangle-free graph on labels 0 through 7 with edges 02,12,27,67,15,36,57,04. Mark A={0,3,5,6}. The [replay](check-adaptive-half-exchange.py) checks every nonempty pair of subsets S of A and T of its complement. This marked half satisfies all fixed-step λ=2 inequalities and all first-derivative inequalities. It fails an adaptive inequality for S={0,3}, T={2,4}. The two sets are identifiable by the permitted anchors: S=A minus the neighborhood of 7 and T=Aᶜ intersect the neighborhood of 0. In this case u=v=1/4 and z=1/4; in common denominator 4096, D=16 and Q=−16. The fixed step ties, while D+(1+z)Q=−1/1024. Thus the new row rejects a marked half that passes even **all** of the unconditioned fixed-step exchanges, not just a restricted selector bank. The graph itself is not a counterexample to Erdős #128.

The current colored host census has 49,849 eight-position orbits, and independent Burnside enumeration gives 6,222 seven-position colored deletion types. The colored relaxation remains exploratory; these particular rows do not yield a competitive global upper bound.
