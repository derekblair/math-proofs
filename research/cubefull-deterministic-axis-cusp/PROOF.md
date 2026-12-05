# Axis–cusp separation improves deterministic exact adjacent cubefull listing to X^(1159/5000+o(1))

Scope: same exact all-pairs gap-one listing for positive cubefull n,n+1≤X and deterministic bit model as the [previous deterministic X^(0.2345+o(1)) proof](../cubefull-deterministic-2345/PROOF.md). This is a proof and exact dispatcher, not a production benchmark, Lean proof, or conjecture resolution. Known literature priority unverified; compare to our own deterministic bound, not Blomer–Schöbel's counting work.

## 1. Which lattice vector is actually short?

For one projected ratio, write its original positive primitive pair as (a,c) with raw dyadic bounds A,C and normalized ratio (a/A)/(c/C). The interval centres lie in a fixed compact subset of (0,∞) with spacing comparable to 1/M for M≈N^h, including after the smooth ratio-graph projection. We can invert this ratio if needed to have A≥C: on the compact range inversion preserves width and spacing up to uniform fixed factors. The (real-normalised) rank-two lattice at a centre t is the image of Z² under
\[
 (a,c)\longmapsto (M(a/A-tc/C),c/C).
\]
Use exact Gauss reduction with rational approximations at sufficient fixed polynomial precision, so the first vector is a shortest nonzero vector of the represented lattice; actual strip and packing statements absorb constants. Exact first vector can alternatively be computed by Gauss on the rational centre and rational scales directly. Its raw integer pair is called an **original axis** vector if a=0 or c=0. Distinguish this shortest-vector event once per strip, separately for each ratio projection.

With K the longest reduced-coordinate bound (up to uniform constants), K≈1/λ₁ where λ₁ is first Gauss length; the product of the long and short bounds is ≍AC/M provided both coordinates may be nonzero. If a shorter coordinate is forced to zero, recover the primitive pair and remaining ratio directly, as in the previous proof. Note that the set of points with short reduced coordinate zero is exactly the projective ratio of the first basis vector. In the axis event this ratio is original 0 or ∞. This exact identification, rather than an inference from average skew, is what couples height geometry to the contact bound.

## 2. Non-axis shortest vectors have balanced-scale moments

For K large enough compared with K₀=√(AC/M), any strip with non-axis shortest vector and longest bound at least K has a raw pair (a,c) satisfying
\[
   1≤|c|\ll C/K,\quad
   \left|(a/A)/(c/C)-t\right|\ll C/(KM|c|).
\]
Choose the absolute implied K/K₀ threshold large. Since C≤A and M≥1, C/(M K) is then uniformly small, so the normalized ratio is within a fixed positive compact interval. In particular \(|a|\asymp A|c|/C\), with O(A|c|/C) possible nonzero integral a for each c (the usual +1 is absorbed because any such a has magnitude ≥1). For each such (a,c), the number of centres it can witness is at most O(1+C/(K|c|))=O(C/(K|c|)), because centres are spaced ≍1/M and |c|≪C/K. Summing a and c gives O(AC/K²) strips. This argument counts arbitrary signed vectors with nonzero coordinates; it does not require a spurious gcd assumption. It excluded the original axis events by definition, so no additional imbalance floor \(\max(A,C)/M\) is needed. For 0<θ<2, dyadic summation gives
\[
 \sum_{\text{nonaxis strips}} K^\theta \ll M(AC/M)^{\theta/2}.
\]
Terms below the fixed K₀ threshold are bounded directly by the strip count; the bounded-log/slack convention handles constants. The ordinary skew moments with the imbalance floor remain available when an argument deliberately does not distinguish the axis.

## 3. Axis shortest vectors have only cuspidal contact in low profiles

In an irreducible positive bidegree-(A₀,B₀) auxiliary component G, write \(d=qA₀+pB₀\) for its gap-zero intersection length. A short-zero fibre arising from an original axis is x=0/∞ (or y=0/∞) in original projective coordinates. It meets the binomial gap-zero curve only at its corresponding cusp, whose single normalized branch has local coordinates \(\lambda z^q,\mu z^p\) with nonzero constants. Both the gap F and G are defined before moving by the two invertible reduced-basis maps. If G divides F it has no gap ±1 point and is discarded. If G is a coordinate-axis factor, handle it in the earlier direct branch.

If A₀<p or B₀<q then \(\min(qA₀,pB₀)<pq\). Irreducibility/non-axis implies G has a term with i=0 and one with j=0 in the cusp chart, so there is a nonzero monomial of weight at most \(\min(qA₀,pB₀)\). Collisions \(qi+pj=qi'+pj'\) with distinct index pairs require differences multiples of p,q and first occur at weight pq. Thus the displayed low term cannot cancel, so the cusp intersection multiplicity is at most \(\min(qA₀,pB₀)≤d/2\). This is true at either cusp and does not require any Hermite torus fibre caps. Geometrically reducible auxiliary factors can be reduced to finite intersections as in the previous constructive proof.

## 4. Uniform weighted lifted recovery over both events

Apply the earlier monomial-filtered integral gap lift and deterministic CRT jet recovery. At a strip, if the first projection's shortest is an axis, its short-zero fibre carries at most half of the d restriction lengths. If long and short size exponents are L≥S, the weighted average first contribution is at most p(L+S)/(2d) in the resulting work exponent, because at least half the restrictions qualify for a short anchor. If non-axis, use the conservative pL/d. Define \(W_x=\sqrt{AC/M}\) up to fixed padding on the axis strips and W_x=K on non-axis strips. Define W_y similarly. Thus strip work for A₀<p or B₀<q is at most \(\widetilde O(W_x^{p/d+\epsilon}W_y^{q/d+\epsilon})\) (as usual read the fixed epsilon with harmless slack). Per-projection moments from section 2 plus the direct axis value give Cauchy–Schwarz bound with exponents \(2p/d,2q/d<2\), and they remain <2 after sufficiently small fixed slack. In particular joint dependence between events across the two projections need not be estimated. Summing over all strips and fixed bases gives aggregate exponent
\[
 C_d=f+h+\{p(v-h)+q(g-h)\}/(2d),\qquad h=9vg/8
\]
up to arbitrary fixed slack. Here v,g are the two class log totals, f is the held-out class. The conclusions hold when forced-zero lattice coordinate strips occur because their direct work is at most the common f+h overhead.

If A₀≥p and B₀≥q instead, \(d≥2pq\); keep the ordinary unconditioned bound \(f+h+(p\ell+q\tau)/(2pq)\) from Gauss moments with the original skew floors. This is why the cusp estimate need not be false-uniformly extended to high-order cancellation; e.g., in a cusp chart a term \(x^p y^q\) added to a local binomial can give restriction vanishing at order 2pq.

The resulting exact envelope for each orientation is the maximum of: f+h; the ordinary high-degree expression above; \(C_{2(p+q)}\) for all cusp-eligible mixed profiles (A₀,B₀≥2); \(C_{p+q+3\min(p,q)}\) covering every linear J≥4; and for J=1,2,3 the smaller of \(C_{p+q+(J-1)\min(p,q)}\) and \(f+h+\max(0,\min(v,g)-1/(2J+1))\). The last expression is the previously established two-projection Farey choice. The smaller d in the two orientations of a shape bounds both conservatively. All affine expansion terms used by the dispatcher are nondecreasing in h; the previously proved deterministic modular/root preprocessing and all other exact branches remain as before. No Hermite table is needed for the improved envelope. The fixed-degree support and compactness constants are unchanged.

## 5. Exact witness and replay

Old 0.234 threshold does not fail merely because of McCormick relaxation: take six exact base logs (145187/10^6, 47294/10^6, 375263/(5·10^6), 24295/10^6, 122347/10^6, 437727/(5·10^6)). Each endpoint weight is exactly one. Its smallest non-affine bound is 234187/10^6; old bidegree-(2,2) terms in all three orientations are 91801491432543/392000000000000, 1873499681093/8000000000000, 33722993409137/144000000000000, each >0.234, evaluated with exact quadratic h. Thus every branch bound is over threshold at this profile, no relaxation needed. New mixed (3,4) term is 25675994568409/112000000000000≈.229249952; here the new dispatcher closes all terms. Witness is an abstract scale profile, not a realised input or algorithm lower bound.

A different exact profile, all six logs=1/12, gives a=b=c=1/6, h=1/32. The (2,2) mixed cost in each orientation equals 89/384≈.231770833; the ordinary branches cost ≥1/4. Hence this work-envelope cannot go below 89/384 even with exact nonlinear arithmetic. This explains the 0.23175 failure, not a proof that the true optimum of the envelope equals 89/384. A strict exact threshold there was not established.

Portable source cubefull-axis-cusp-dispatch.py; run with argument 1159/5000 or use its default. SciPy/HiGHS proposes only, no pruning without checking a sparse nonnegative rational Farkas vector y and strict bound sum_i min(0,(yA)_i)+yb>0 for row system Ax+b≤0, x∈[0,1]^6. At 1159/5000 the source passed all 12 cases: 8457 LP queries, 3981 strict exact witnesses, 238 branch nodes, max depth15. Additional stdlib source cubefull-axis-cusp-controls.py verifies profiles and exact lattice/cusp mechanisms; no experimental run over actual adjacent cubefull pairs.

## Why the simple weighted-simplex support substitution does not lower h

The existing ratio-tensor jet construction needs "all evaluated coordinates share a common real row factor rho times the normalized ratio monomials." With arbitrary support, this requires bihomogenizing to the common bidegree (I,J) of its coordinate maxima. At equal splits within the two class totals v,g, all integer raw-coordinate heights then equal \((Iv+Jg)/2\), independent of monomial position, so a weighted-simplex support does not contribute distinct raw weights iv+jg and does not beat the rectangle by the proposed first-r jet calculation. Using a different denominator for each monomial removes the common row factor and introduces two varying radial parameters. This blocks that direct proof replacement, not other arithmetic formulations that avoid projective homogenization.

### Solver-free archived replay

The accompanying tape contains every successful rational pruning certificate. The standard-library reader applies the exact nonnegative combination to the actual rows, verifies positive margin on the complete unit box and consumes every entry; missing entries only withhold pruning. It does not import SciPy. The archived exact tape replay and the original SciPy-proposed transcript agree. Run `bash REPLAY.sh`. The fixture controls are independent of the certificate generator.
