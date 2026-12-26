# Convex order for order-polytope cap deficits and all clone moments

December 7, 2026. Extends the second-moment clone inequality in VarianceFacetOdds.md to an entire convex-order theorem. This is a universal inequality for every finite poset and arbitrary two marked cap sets; it is not a resolution of 1/3–2/3.

## 1. Exact finite grid theorem

Let Q be any finite exterior poset and take its uniform weak order-preserving maps to {0,…,q}. For arbitrary subsets A,B of Q define a and b as the minimum coordinate in the respective set, using q for an empty set. Let c=min(a,b) and Y=b−c. Expectations are over these maps.

For every integer threshold t≥0,

    E(b+1) E[(Y−t)_+] <= E Y E[(b+1−t)_+].

Here (x)_+=max(x,0). At t=0 both sides agree. Thus Y is dominated in convex order by the random variable that equals b+1 with probability α=E Y/E(b+1) and 0 otherwise, with the Bernoulli choice independent of b. Their means agree, and the stop-loss inequalities at integer thresholds imply them at every real threshold by linear interpolation; these characterize convex order on this finite range.

To prove it, use integer counts W(s,t)=#{a≥s,b≥t}, H(s)=W(0,s), R(s)=W(s,s)/H(s), and m_t(s)=H(s+t)/H(s), with H=0 beyond q. For s∈[0,q] the denominator is positive. Condition on b≥s, a principal lower box. The precise finite-box correlation injection from MinimalFacetOdds.md gives

    W(s,s+t) >= H(s) R(s) m_t(s).

Both R(s) and m_t(s) are nonincreasing in s. For the second ratio this is the shifted-box argument of VarianceFacetOdds.md: translate coordinates by −s in the conditional box b≥s. Its domain is [−s,q−s] with B-coordinates at least zero. If s<s', both boxes come from the common domain [−s',q−s] with the same B lower bounds, the first by an increasing lower restriction and the second by a decreasing upper restriction. Correlation orders probabilities of the extra lower event b−s≥t in the shifted domains. For R use the lower event a−s≥0, i.e. all A-coordinates at least zero. If either cap set is empty then the corresponding cap is fixed at q, and the same conclusion is immediate (m_t(s)=1[q−s≥t] or R(s)=1). If s+t>q the numerator vanishes. The argument also covers overlap of A and B.

Weighted Chebyshev on the common nonincreasing sequences, with weights H(s), yields

    (sum H)(sum W(s,s+t)) >= (sum H R)(sum H m_t).

Indeed the Chebyshev difference is a sum over unordered distinct index pairs of products of nonnegative weights and same-sign differences. Summing over s first for each exterior word gives the exact identities

    sum H = sum_words (b+1) = f_q,
    sum H R = sum_words (c+1) = C_q,
    sum H m_t = sum_words (b+1−t)_+ = d_q,
    sum W(s,s+t) = sum_words min(c+1,(b+1−t)_+) = a_q.

Subtracting pointwise leaves (b−c−t)_+, so d_q−a_q=sum_words (Y−t)_+. Since f_q−C_q=sum_words Y, rearrange the Chebyshev inequality to f_q(d_q−a_q)≤(f_q−C_q)d_q. Divide by the square of the number of exterior maps to get the displayed theorem.

## 2. Continuous theorem

For uniform Lebesgue measure on Q's order polytope in [0,1]^|Q| use the same caps, with 1 for an empty set, and put F=E b, M=E c. Scaling the finite grid by q and taking t=floor(q τ), the uniform grid Riemann sums converge to order-polytope volumes, since the polytope and all relevant piecewise-linear level boundaries have measure zero (constant caps are harmless). Thus for every τ≥0,

    F E[(b−c−τ)_+] <= (F−M) E[(b−τ)_+].

Equivalently Y=b−c is convex-order dominated by an independent mixture of b with 0, with success weight (F−M)/F. For any convex φ with φ(0)=0 on [0,1],

    E φ(b−c) <= (1−M/F) E φ(b).

This follows from equality of means and the usual representation of convex functions by affine functions plus nonnegative mixtures of positive parts, or by piecewise-linear approximation. The full convex-order statement is stronger than any single clone moment, and exchanging a,b gives the companion bound for the other positive cap difference. In particular E[(b−c)^r]≤(1−M/F)E b^r for all real r≥1, and combined two-sided absolute-gap moments follow by summing the exchanged bounds. At r=1 equality holds. The old variance clone inequality is r=2.

## 3. Infinite two-sided clone inequalities for extension counts

Let P have distinct marked minima v,u, n vertices, with exterior Q=P−{v,u}. Let a cap the successors of v, b cap the successors of u, and c=min(a,b). Write D=e(Q), f=e(Q+u)=e(P−v), C=e(Q+w), where the new minimum w has the union of the two successor sets. For any integer p≥1 let h_p count extensions of Q plus p incomparable labeled clones of u, each below u's successors. Let A_p count extensions of Q plus v and p clones u_j, with v below all u_j as well as its original successors.

The exterior-normalized volume of the A_p poset is

    V_p = E integral_(s=0)^c (b−s)^p ds
        = [E b^(p+1) − E(b−c)^(p+1)]/(p+1).

For a fixed exterior point, the v coordinate can run from 0 to c, and each of the p new coordinates independently runs between v and b, so this is exact. Applying the convex order theorem gives the lower bound

    (p+1) F V_p >= M E b^(p+1).

There is also an upper bound V_p≤M E b^p. For fixed s, condition on a,b≥s and translate the exterior box down by s. As in the earlier upper wedge bound, compare with the unshifted entire box using lower/upper restrictions of a common box. For every t≥0, the conditional probability that b−s≥t is at most the original probability that b≥t. Therefore its p-th moment is at most E b^p by tail integration. Integrate over s with weight P(c≥s) to get the bound. This argument can equally be run on a finite grid and passed to the continuous limit.

Normalize extension counts as order-polytope volumes: F=f/[(n−1)D], M=C/[(n−1)D]; V_p=A_p (n−2)!/[(n+p−1)!D], and E b^j=h_j (n−2)!/[(n+j−2)!D]. Cancellation proves the exact all-orders inequalities

    (p+1) f A_p >= C h_(p+1),
    (n−1) D A_p <= (n+p−1) C h_p.

At p=1 these reduce to the previous second-moment clone inequality and upper wedge bound. Combining them also gives an explicit normalized consecutive clone-moment constraint:

    (n−1) D h_(p+1) <= (p+1)(n+p−1) f h_p.

The infinite family does not on its own improve the published-in-draft 41/40 minimum near-tie window or give an unrestricted balance witness. It provides all convex moment comparisons, not only one numerical second moment.

## Verification

CapDeficit.lean kernel-checks the pointwise integer residual identity and homogeneous deficit cross-product algebra in Lean 4.36.0 (standard propext and Quot.sound, no sorry/native_decide). The weighted Chebyshev inequality and box-injection algebra are previously checked in VarianceFacetOdds.lean and MinimalFacetOdds.lean; the new full composition and continuous-limit proof are written, not end-to-end Lean.

cap-deficit-replay.cjs independently enumerates 650 random exterior weak-map instances with arbitrary cap subsets (including overlap or empty sets), 381,102 literal maps, 3,913 stop-loss thresholds, 39,396 conditional-box and association cross-products, 2,600 convex moment checks. Independent clone-count subset DP checks 2,000 inequalities (500 systems, p=1…4). All exact integer arithmetic, zero failures. Neon provider quota was still in effect; no alternate model or completed peer review. Underlying order-polytope and correlation literature: Chan–Pak correlation survey https://www.math.ucla.edu/~pak/papers/Correlation17.pdf; this is a derivation from the previously reviewed finite-box injection. No priority claim or solved-total increment.
