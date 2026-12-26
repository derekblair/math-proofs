# Exact complex phase interpolation norm and a noisy-oracle obstruction

The [dyadic phase reduction](UNIVERSAL-DYADIC-PHASE-CAPP.md) requires a phase estimator at growing order q. The previous [signed interpolation](SIGNED-PHASE-MODULUS-TRADEOFF.md) is a way around growing order at expensive accuracy. At an opaque expectation interface the expense is inherent: **even complex correlated coefficients have exponential cost exp(Θ(m/q²)) at worst, and adaptivity does not remove the accuracy requirement in a noisy black-box model.** This is not a lower bound on circuits or on algorithms working directly from their descriptions.

## Sharp norm for arbitrary phase vectors

Fix integer q≥4 and put h=2π/q. On {0,1}^m let A_b(x)=exp(ih b·x) for b∈(Z/q)^m. The dictionary may include arbitrary constant unit phases multiplying A_b; this does not change the complex coefficient mass. Let F(x)=exp(iθ·x). For each j rotate by the first q-root of the enclosing arc: this is pointwise multiplication by one dictionary atom and permutes the dictionary. In these coordinates 0≤θ_j≤h. Then
```
min {sum_b |c_b| : F = sum_b c_b A_b}
  = ∏_j cos((θ_j−h/2)/2) / cos(h/4).
```
For the upper bound, interpolate each coordinate with the two adjacent nodes using coefficients (e^(ih)−e^(iθ_j))/(e^(ih)−1) and (e^(iθ_j)−1)/(e^(ih)−1). They sum to 1 and synthesize both bit values. Their absolute values add to [sin((h−θ_j)/2)+sin(θ_j/2)]/sin(h/2) = cos((θ_j−h/2)/2)/cos(h/4). Expand the product; any correlations permitted in another representation can only increase the minimum. To see this, use the complex linear functional
```
L(G) = E_U G(X) exp(−i(h/2) ∑_j X_j),
```
where U is uniform on the Boolean cube. Each dictionary atom correlates at most ρ^m in absolute value with L, where ρ=cos(h/4), since each angular distance from the midpoint to a grid node is at least h/2 modulo 2π. The value on F has absolute magnitude exactly ∏_j cos((θ_j−h/2)/2). Taking the triangle inequality proves sharpness.

At the midpoint θ_j=h/2, approximation in uniform norm within ε∈[0,1] therefore costs **exactly (1−ε)ρ^(−m)**: L(F)=1 and ||L|| as a functional on the uniform norm is 1, while scaling the exact interpolation achieves the bound. In particular a constant-error uniformly accurate synthesis with polynomial total absolute coefficient mass needs q=Ω(√(m/log m)). This is independent of the number of terms and allows all signs, complex phases and correlations. The midpoint is an actual integer dyadic score phase when q is dyadic.

For synthesis via Fourier shapes, the preceding signed scheme also works with these complex coefficients: sample from their normalized absolute values, and multiply the selected lower-order phases by the known coefficient phases. The latter are extra coordinatewise Fourier-shape factors, not changes to the target query. The peak absolute mass improves from sec(π/q)^m to the optimal sec(π/(2q))^m, with the same asymptotic seed tradeoff. Cosine pairs recover low-order complex expectations when q is dyadic and ≥4. This change still supplies no general growing-order phase estimator.

## Even adaptive queries cannot eliminate adversarial error at an opaque interface

An oracle for an underlying unknown probability law μ on the Boolean gate vector returns E_μ A_b with adversarial absolute error at most η, for any requested b. This grants full complex low-order results (and thus arbitrary global shifts and real-part queries), arbitrary adaptivity and unlimited query count. Let F(x)=exp(i(h/2)∑x_j), f=Re F, and H=f−E_U f. Define two positive (nonnegative suffices) probability laws by dμ±/dU=1±H/2. Since |H|≤2 and its mean is zero, these are valid. For all b,
```
| E_μ+ A_b − E_μ− A_b |
  = | E_U A_b H | ≤ 2ρ^m.
```
In fact the two correlations with F and its conjugate are each at most ρ^m by the same midpoint factorization, and |E_U f|≤ρ^m, |E_U A_b|≤1. Meanwhile the difference in the high phase cosine expectations is Var_U(f). From f²=(1+Re(F²))/2, |E_U F²|=cos(h/2)^m≤ρ^(2m), and |E_U f|≤ρ^m, the variance is at least 1/2−(3/2)ρ^(2m). Thus for ρ^m≤1/4 the target gap is at least 13/32, but one oracle transcript (the midpoint, i.e. the exact U answers) is legal for both at tolerance η≥ρ^m. No deterministic or randomized adaptive procedure with that transcript can guarantee target error below 13/64 on both, with success probability above 1/2. Dyadic rounding of the two laws preserves a constant gap and changes the tolerance by at most a constant factor when rounded in total variation to o(ρ^m). No promise is made that these two laws arise from polynomial-size threshold layers over uniform inputs.

This barrier concerns substituting an opaque lower-order *approximate phase* interface, not exact access, data-dependent query references carrying new bottom gates, nonlinear circuit structure, or direct threshold CAPP. [Williams' ACC∘THR algorithms](https://arxiv.org/abs/1401.2444) obtain their savings for fixed depth and modulus and do not supply the required uniform accuracy/cost tradeoff. A route that uses the bottom threshold structure, or can tolerate exponentially accurate lower-order counts at low cost, is not excluded.

## Replay

Run `node replay-phase-atomic-norm.cjs`. For q=4,8,16 the code checks 170 interpolation patterns, 14,508 grid atoms, 43,524 factorizations of literal phase-sum numerators and 13 variance identities exactly in Z[z]/(z^q+1). Numeric inequalities are supplementary; the matching norm and oracle bounds are proved above. No full theorem Lean formalization or priority claim.
