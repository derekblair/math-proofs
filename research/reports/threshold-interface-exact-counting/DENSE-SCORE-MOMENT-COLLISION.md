# Dense circuits can hide an acceptance gap from several exact score moments

2026-12-03 extension to [the density-preserving Fourier compiler](DENSE-SCORE-FOURIER-MASK.md). For arbitrarily large n there are polynomial-size dense depth-two threshold circuits with a common positive cutoff, whose acceptance probabilities differ by 1−o(1), although every score power up to order r=Θ(√log log n) has identical Fourier coefficients below d=Θ(log n). This remains true after fixing any b<d inputs, with comparison degree <d−b. Every variable is essential for the higher-acceptance Boolean output. This concerns a score-moment interface, not a lower bound for explicit-circuit CAPP.

## An integer Prouhet-type pair with a large cutoff gap

For r≥1 put L=2^(2r+3) r(r+1). On the nodes j=0,…,r let ℓ_j(z) be the Lagrange basis for interpolation. For every polynomial p of degree at most r,

    p(1)−p(−1) = Σ_j w_j p(Lj),
    w_j = ℓ_j(1/L)−ℓ_j(−1/L).

On |z|≤1 the derivative bound |ℓ'_j(z)|≤r(r+1) binomial(r,j) follows by differentiating the r-factor numerator and bounding each surviving product by (r+1)!; the denominator has magnitude j!(r−j)!. Thus Σ|w_j|≤2r(r+1)2^r/L=2^(−r−2). Each w_j can be multiplied by A=L^r r! to become an integer, directly from its interpolation formula.

Form the signed integer measure

    ν = Aδ_1 − Aδ_(-1) − Σ_j A w_j δ_(Lj).

It annihilates the first r power moments and the zeroth moment. The positive and negative parts have common integer mass M, with A≤M≤A(1+2^(−r−3)), and the positive part has at least A mass at +1, the negative at least A mass at −1. Before padding, their normalized acceptance gap at cutoff 1 is at least 1−2^(−r−2). There is no node overlap at ±1 because L>1.

Take q a power of two with 2^(r+3)M≤q<2^(r+4)M. Replicate both measures floor((q−1)/M) times and fill the remaining (at least one) atoms identically. Use zeros, with at most the final atom changed to +1, so that the number of atoms ≤0 in the positive distribution is odd. Padding preserves all matched moments and loses at most 2^(−r−3) in the gap. Thus there are integer tables f₊,f₋ on F₂^k with uniform k-bit index (q=2^k), first r moments equal, cutoff gap at least 1−2^(−r−1), and a nonempty odd-sized sublevel set f₊≤0. The positive table contains +1.

## Encode a moment pair at a single Fourier level

Use simplex syndrome coordinates as in the preceding report: h=q−1 input bits indexed by the nonzero k-vectors, mapped to their linear sum L₀ in F₂^k. Each nonconstant syndrome character lifts to *exactly* d=q/2 Boolean Fourier coordinates in its support. Here “degree d” refers to the support size of each such character, not the number of characters. Hence any function of the syndrome has a constant plus only degree-d terms; multiplying its coefficients by q makes them integers. The finite-difference compiler realizes such scores up to the common positive scale q 2^h d! with 2n·2^h fully dense ±1 gates (plus an all-true gate for the constant).

To ensure all n=gh input variables affect the high-acceptance output, use g≥2 groups of h bits. Put I_j=[the j-th syndrome is nonzero] for j≥2, computed by the same syndrome compiler. Take W=g+1 and compare

    S₊ = W f₊(L₁)+Σ_(j≥2) I_j,  S₋ = W f₋(L₁)+Σ_(j≥2) I_j

to W+1 (scaled by the common compiler scale). At primary values ≥2 both pass, at ≤0 both fail, and at value 1 they pass exactly when one tail group succeeds. Relative to the single-group acceptance gap, this loses at most q^{−(g−1)}. For each coordinate v of the primary group, translation by its nonzero syndrome label cannot preserve an odd-sized subset (its orbits have size two); choose a tail success to witness that coordinate's influence. For every tail coordinate, choose primary value 1 and make all the other tail groups fail; toggling that coordinate from zero syndrome makes it pivotal. The target is therefore genuinely an n-variable Boolean function.

Independence of group syndromes shows E[S₊^j]=E[S₋^j] for j≤r, by binomial expansion. Every power is still a function of the group syndromes. All its nonconstant Fourier terms have degree at least d, because a nonzero character in at least one disjoint group has degree d. Therefore the **difference** of each pair of score powers has no Fourier coefficient at degree <d, including its constant. After fixing b inputs, all remaining terms still have degree at least d−b. This is exact, including adaptively requested shallow restrictions.

Here log q=Θ(r²); choose g=2^h, so log n=Θ(h), r=Θ(√log log n) and d=Θ(log n). Gate counts O(ng2^h) are polynomial. Scores f are at most Lr in magnitude, so the compiler and aggregation weights have polynomial bit length. The exponential dependence of n on h is explicit; this does not claim the same range of matched moments for arbitrary fixed circuit size.

Run node check-dense-score-moment-collision.js. Exact signed-integer checks validate 30 distributions, 495 equal moments, the gap and padded atom counts, and 2,047 nonzero translation tests for the first table. The earlier compiler replay independently verifies the threshold construction and Fourier mask. No general Lean verification or priority claim. The result does not rule out inspecting full circuit descriptions, higher or other nonlinear summaries, distribution tails, or general CAPP algorithms.
