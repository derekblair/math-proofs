# Randomized additive approximation of arbitrary explicit survivor profiles

This report is about the ideal spectral selection score, not a cipher, physical measurement implementation, or real attack. It proves a randomized additive approximation scheme in the size of the **explicit local assignment table**. It does not assume a fixed number of spectra, equal spectra, one survivor, or enumerated product atoms.

Let each allowed survivor profile be a fixed set of coordinates (different sizes are allowed). The cells of a profile are its possible local symbol tuples; write q_I for its alphabet-size product and M=Σ_I q_I. On a joint spectral atom z one may route to one offered cell (I,z_I). A rational lottery over such choices induces an aggregate law W over all M cells. The score is G(W)=Σ_I(Σ_a √(W_Ia/q_I))².

**Theorem.** Given explicit allowed rows and rational independent coordinate spectra, ε∈(0,1] and failure tolerance η∈(0,1), there is a randomized algorithm, polynomial in explicit input length, 1/ε and log(1/η), that returns a lottery over at most M total cell priority orders. Each order chooses the greatest offered cell and is defined on every input atom. With probability at least 1−η over construction, the returned policy has true score at least optimum−ε. The number of joint atoms sampled is O((M log(M+1)+log(1/η))/ε²). This also holds for a correlated law given an efficient exact joint sampler and the same score objective. The result does not impose additional exact marginal quotas on the deployed rows and does not claim relative error, exact optimum, or runtime polynomial in log(1/ε).

## Policy representation and uniform sampling bound

For any law of z, including a finite empirical law, the attainable W-polytope is the convex hull of winner distributions of total priority rules. The support function in any direction t is achieved by returning the highest offered t cell, using a deterministic total tie-break; hence the two compact polytopes have the same support function. All lotteries use the same fixed allowed profiles and can execute on atoms omitted from the sample.

For a fixed order σ, let Pσ and Qσ be its true and empirical winner laws on M cells, using a common iid sample of N atoms. Use the convention H²(P,Q)=Σ_a(√P_a−√Q_a)². Jensen's inequality (or −log x≥1−x) gives H²(Q,P)≤D(Q||P). [Agrawal's finite-sample multinomial KL bound, Theorem I.3](https://arxiv.org/pdf/1904.02291) implies E exp(N D(Qσ||Pσ)/2)≤2^(M−1); zero-probability cells may be dropped for this bound. Thus the probability that any of at most M! rules has H>ε/8 is at most
`M! · 2^(M−1) · exp(−N ε²/128)`.
For η/2 confidence budget, it suffices to use a sample size at least `(128/ε²)((M−1) ln 2 + ln(M!)+ln(2/η))`. Integer ceilings of binary-log upper bounds suffice to choose N with no transcendental arithmetic.

The same event simultaneously controls every lottery, even one chosen after seeing the sample. Indeed Cauchy–Schwarz gives
`sqrt((Σ_j λ_j P_j(a))(Σ_j λ_j Q_j(a))) ≥ Σ_j λ_j sqrt(P_j(a) Q_j(a))`,
so H² is jointly convex. Also G(W)=||T√W||₂², with componentwise roots and a linear map T whose disjoint row blocks have entries 1/√q_I and norm one. Therefore each ||T√W||₂≤1, and
`|G(P)−G(Q)| ≤ 2||T(√P−√Q)||₂ ≤ 2H(P,Q)`.
Uniform score error is at most ε/4 on this event. Independence of coordinates is not used here; it suffices to sample iid joint atoms.

## Empirical optimization by a rational LP

For each sample index create one nonnegative flow variable per offered cell, constrained so that each sample's total flow is 1/N. Aggregate W by summing its incident variables. Write the empirical score as
`Σ_I (Σ_a W_Ia+2Σ_(a<b)√(W_Ia W_Ib))/q_I`.
For each same-row pair replace √(ab), a,b∈[0,1], by the minimum of the tangents (ta+b/t)/2 across a finite positive rational grid. Take δ=ε/(2M). Include δ and 1/δ; between them use geometric ratio 1+δ, clipping the last step to 1/δ. The grid length is polynomial in 1/δ and the rational entry bit lengths are polynomial. With positive a,b the optimal t is t*=√(b/a). If t*<δ, evaluating at δ gives a value no greater than δ; if t*>1/δ, use the symmetric estimate at 1/δ. The same endpoints handle zeros. Otherwise choose t=t* u with 1≤u≤1+δ and use (u+u^−1)/2≤1+δ/2. In all cases each approximation lies above the geometric mean and within δ.

Use an auxiliary variable y per pair, constrained nonnegative and below every grid tangent at that pair. The score with each √(ab) replaced by y is linear. The total cross-term coefficient is Σ_I(q_I−1)≤M, so the resulting maximum at any W lies between G(W) and G(W)+ε/2. Solving the explicit rational LP yields a rational W at most ε/2 below the best empirical score. The number of flow variables is at most N times the number of rows; the tangent constraints are polynomial in M and 1/ε. Unobserved cells have aggregate zero and may be retained.

The empirical priority hull has a strong rational support oracle: sort by t and select each sampled atom's highest offered cell. Apply the same constructive support-to-vertex decomposition as in the one-survivor report, recording a priority with every returned vector. Its proof does not require independent spectra; empirical winner vectors have common denominator N. At most M nonzero rational weights suffice by the unit-mass constraint. The algorithm outputs such a lottery, not just a value. Use the same lottery on the true law. The two ε/4 transfers and empirical ε/2 optimization give true regret at most ε. Arbitrary-value guessing except the stated score and any downstream physical synthesis are out of scope.

Exact finite-spectrum sampling can use uniform integer rejection with each coordinate's common rational denominator. Each attempt accepts with probability at least 1/2; a per-draw cutoff of ceil(log₂(2Nn/η)) attempts over all n coordinates and N samples gives total cutoff probability at most η/2 by coupling. The resulting capped algorithm is polynomial in the stated bit parameters. A returned lottery can be sampled with exact rational probabilities at expected polynomial bit cost.

## Relation to the two-survivor price barrier

The earlier independent-set reduction concerns exact or exponentially high precision evaluation at arbitrary pair dual prices. It does not rule out this randomized additive scheme. Conversely the present algorithm does not produce the deterministic logarithmic-in-precision optimal policy algorithm available with one survivor. The number M is the sum of the explicit profile alphabet products, not merely the total number of coordinate symbols; if rows are represented implicitly, M can be exponentially large.

Novelty is not claimed for the concentration inequality, tangent approximation or priority-hull methods. The mathematical composition applies to the stated ideal optimization model. No priority or real-encryption claim.

Run `python3 replay.py` for 4,016 exact rational tangent checks, plus 420 overlapping-profile policy checks over 6,387 literal atoms. `TangentGrid.lean` checks local mean, clipping and ratio inequalities and the regret telescoping on Lean 4.34.1. The concentration argument, LP optimizer and hull decomposition are the written theorem, not an end-to-end implementation or Lean proof.
