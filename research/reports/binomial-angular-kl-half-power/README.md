# A uniform half-power bound for binomial empirical relative entropy

This is a partial result on Agrawal's binomial moment-generating-function conjectures. It establishes the conjectured singular power uniformly in n and p, and proves both stated inequalities on explicit intervals near x=1. It does not settle either inequality on its full parameter range.

Let K∼Bin(n,p), n≥1. Write d(q||p) for Bernoulli relative entropy with natural logs. Define D=d(K/n||p) and D_+=D 1_{K>np}. Given x∈[0,1), put a=1−x. The uniform bounds are
`E exp(x n D_+) ≤ 2+√π + 1/√(2a)`,
`E exp(x n D) ≤ 2+√π + √(2/a)`.
Consequently [Agrawal's Conjecture IV.2 and IV.1](https://arxiv.org/pdf/1904.02291) hold, respectively, for x≥168/169 and x≥80/81, including both signs of the one-sided branch by reflection. The square-root blow-up exponent is optimal up to a prefactor by the fixed-interior-p normal limit as n grows.

## Angular metric and mass comparison

For p=0 or 1 the sampled divergence is zero almost surely, so take 0<p<1. Let θ(u)=arcsin √u. The Bernoulli affinity is cos(θ(q)−θ(p)). Applying Jensen to the logarithmic likelihood square root gives
`d(q||p) ≥ −2 log cos(θ(q)−θ(p)) ≥ |θ(q)−θ(p)|²`.
For the second inequality on an angle t≥0, differentiate −2 log cos(t)−t² and use tan(t)≥t on [0,π/2). The same inequalities at q∈{0,1} follow by continuity (or by direct substitution).

For q=k/n the exponentially tilted mass is exactly
`P_p(K=k) exp(x n d(q||p)) = c_n(k) exp(−a n d(q||p))`,
where `c_n(k)=P_q(K=k)`. For 1≤k≤n−1, the factorial inequalities of [Robbins](https://doi.org/10.2307/2308012) give
`c_n(k) ≤ 1/√(2πn q(1−q))`.
Indeed the logarithmic factorial correction in the numerator is less than 1/(12n), whereas even the first denominator correction exceeds 1/(12k+1)>1/(12n). The two endpoint terms are at most one each.

For each interior k, take the distinct interval I_k=[(k−1)/n,k/n] when k/n≤1/2 and I_k=[k/n,(k+1)/n] otherwise. They are disjoint up to endpoints. The density f(u)=1/√(u(1−u)) decreases below 1/2 and increases above, so the chosen interval satisfies
`c_n(k) ≤ √(n/(2π)) ∫_(I_k) f(u) du`.
After the substitution u=sin²θ, the measure on the right is √(2n/π) dθ. Each chosen interval has θ-width at most arcsin(1/√n), because the derivative is monotone toward its outer endpoint on each half. For n≥2, convexity of arcsin on [0,1/√2] bounds this by `c/√n`, with `c=π/(2√2)`. There are no interior terms when n=1.

## Gaussian comparison on the angular grid

Write θ_p=θ(p) and c_n=c/√n. For every θ in the image of I_k,
`|θ(k/n)−θ_p| ≥ max{|θ−θ_p|−c_n,0}`.
Therefore the full interior tilted sum is at most
`√(2n/π) ∫_ℝ exp(−an max{|θ−θ_p|−c_n,0}²) dθ`.
The integral is `2 c_n + √(π/(an))`: a plateau of width 2c_n and two Gaussian half-tails. Multiplying gives `√π+√(2/a)`. Add at most two for the endpoint terms.

For the upper branch only k/n>p contributes to the tilted part. On its assigned intervals we have θ≥θ_p−c_n and
`θ(k/n)−θ_p ≥ max{θ−θ_p−c_n,0}`.
Use the same plateau and only the right Gaussian half-tail; the resulting upper bound is `√π+1/√(2a)`. The top endpoint contributes at most one, and the un-tilted lower branch contributes at most one. This proves the other displayed inequality.

The one-sided conjectural upper bound is met whenever
`(2+√π)√a + 1/√2 ≤ 1`, which holds for a≤1/169. The two-sided conjectural upper bound is met whenever
`(3+√π)√a + √2 ≤ 2`, which holds for a≤1/81. Both cutoff inequalities are verified in Lean separately from the analytic proof.

## Consequence for arbitrary finite alphabets

For an s-cell multinomial distribution with empirical distribution P̂, the standard conditional count split in [Agrawal, Theorem I.3 and its proof](https://arxiv.org/pdf/1904.02291) writes nD(P̂||P) as the binomial count divergence of the first cell plus the remaining empirical divergence scaled by its random sample size. Condition on the first count, apply a uniform bound to the smaller conditional multinomial, and induct; a zero remaining sample size contributes zero. Thus
`E exp(x n D(P̂||P)) ≤ (2+√π+√(2/(1−x)))^(s−1)`.
This yields exponent (s−1)/2 as x approaches one, with a prefactor exponential in s. For any fixed interior law, the limiting likelihood-ratio distribution supplies the matching singular exponent; it does not imply the uniform finite inequalities. This result complements the existing [finite-size polynomial bound of Guo and Richardson](https://arxiv.org/abs/2003.08614), which is a distinct type of guarantee.

## Verification and limits

The analytic inequalities and extension are written proofs. `Cutoffs.lean` checks the two explicit parameter interval inequalities in Lean 4.34.1, and `AngularKernel.lean` checks the logarithmic Jensen step and the trigonometric Gaussian comparison. `SelfMode.lean` proves the exact interior self-mode prefactor from Mathlib's Stirling sequence monotonicity and limit. In terms of the normalized sequence S, the correction is S_n/(S_k S_{n−k})≤1/√π by S_n≤S_k and S_{n−k}≥√π. Run `bash path/to/Verify.sh` from a configured Mathlib checkout. `ArcMesh.lean` verifies the convexity and chord bound for arcsin, plus both half-interval angular cell-width comparisons. `GaussianPlateau.lean` verifies exactly both schematic shifted Gaussian integrals. `BinomialTilt.lean` proves the exact likelihood tilt identity. `OutwardWeight.lean`, `OutwardCells.lean`, `KLAngle.lean`, `CellDomination.lean`, and `Envelope.lean` prove the actual disjoint finite grid bounds and Gaussian domination. Finally `BinomialWholeBound.lean` proves the two-sided finite-sample bound from the literal finite sum with Bernoulli binomial masses, all n≥1 and p∈[0,1], including the degenerate endpoints. Its `agrawal_two_sided_near_one` theorem proves the original two-sided conjectural inequality on x≥80/81 and x<1 end to end. `LeftEnvelope.lean`, `BinomialOneSided.lean` and `BinomialReflection.lean` prove the lower finite bound, exact binomial normalization, actual upper/lower reflection and both probability endpoints. The final one-sided closed theorems prove the original one-sided inequalities for x≥168/169 and x<1, for all n≥1 and p∈[0,1]. The stronger written and interval-certified results in the adjacent reports are not part of these end-to-end Lean theorems. `replay.py` is a numerical spot check only. Targeted primary-source searches found no exact match to this uniform finite bound, but direct Google results could not be inspected and priority is not claimed. Do not cite this as a proof of either full conjecture.

### Sharp two-sided comparison in Lean

The unimodality and exact mode-envelope modules compare the literal finite binomial sum to the variational integral, with additive correction 2+√π. `SharpWholeComparison.lean` proves this comparison unconditionally. `ConditionalSharpCutoff.lean` proves the larger x≥27/28 cutoff if supplied the corresponding variational value bound 1.0858; that premise is checked separately by the directed interval program in the adjacent report, not in Lean. It is an explicit premise, not a new axiom.

### Sharp one-sided comparison in Lean

`PoissonAngular.lean`, `PoissonClamp.lean`, and `SharpLowerComparison.lean` prove the comparison from the actual finite binomial lower tail to the actual one-dimensional Poisson integral, including its exact scaling and the same additive correction 2+√π. The comparison is unconditional. `ConditionalPoissonCutoff.lean` proves both one-sided cutoffs at x≥77/78, using exact reflection and a premise on the appropriate variational value. The global bound 0.5725 for that value is certified separately in the adjacent Poisson report, not inside Lean.

### Exact single-endpoint tails in Lean

`ActualSingleEndpoint.lean` proves the literal finite-binomial lower and upper bounds for every 0≤x<1 when np≤1 and n(1−p)≤1, respectively, including p=0,1. It derives the actual one-atom formula and uses `SingleEndpoint.lean` for its scalar bound, so there is no numerical or external probability premise in these two theorems.
