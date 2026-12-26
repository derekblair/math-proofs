# Sharp critical KL with regular budgets, in both introduction orders

Written proof, not Lean-verified or independently reviewed; no priority claim. For adapted binary observations in [0,1], at a genuine bounded stopping time τ≤n call the budget regular if A_τ≥1 and τ−A_τ≥1. The worst restricted critical expectation is
```
sup E[exp(D_τ) 1_regular] = Θ(sqrt(n) (log n)^(3/4)).
```
It includes deterministic τ=n, which already attains the lower. This closes the logarithmic gap on the entire regular sector, not merely the introduction orientation in the [prior energy proof](RANDOM-BUDGET-REGULAR-ENERGY-UPPER.md). It does not change the unrestricted critical Θ(n^(5/4)) or close the full hindsight crossover.

For any fixed 0≤α<β<σ<1 there is also a sharp near-critical statement at the deterministic end:
```
sup E[exp(sD_n) 1_{n^α≤A_n≤n^β}]
 ≍_(α,β,σ) min(sqrt(T log n),sqrt n (log n)^(3/4))
    for T=(1−s)^−1≥n^σ,
```
with T infinite at s=1. Thus adaptivity changes even the logarithmic exponent of the regular contribution compared with a fixed iid Bernoulli rate.

## An orientation-independent energy

Work first with categorical Bernoulli data and partition by which label is observed first. Designate the label that appears **second** as the success label throughout a path in that part. At a fixed second-label first time s≥2 use exactly W_t^rho, u=t−rho, r=(k−rho)/u and a=A/t from the prior energy proof, where k and A refer to this second label. Put h=r(1−r). Choose a smooth even function χ with values in [0,1], zero on |v|≤1/4 and equal to one on |v|≥1/2. Define the new energy on the closed square by
```
d(r,a)=h χ((a−r)/h),    Φ(r,a)=d(r,a)^2,
```
and Φ=0 at h=0. This is a replacement for the orientation-specific squared positive part.

The gradient is bounded in norm by C sqrt(Φ), and Φ has a uniformly bounded Hessian on the open strip 0<r<1 (the derivatives extend sufficiently for a uniform first-order Taylor remainder on the closed square). To check this, in the cutoff transition |(a−r)/h| is bounded and derivatives of h are bounded. First derivatives of d are then bounded after the product cancels the 1/h; its second derivatives are O(1/h). Since d≤h, the two terms in the Hessian of d² are bounded. Outside the transition d is zero or h and the estimates are immediate; at r=0,1 the gradient tends to zero since it is O(h).

When Φ is nonzero, |a−r|≥h/4. If h≥C_0/t with C_0 sufficiently large, the next predictable fraction a'=(A+p)/(t+1) satisfies |a'−r|≥h/8. The exact old identities give
```
z−u/(t+1)=u(r−a')(x−y),
π−r=u h (x−y)/z,
p−a=(A+p)(B+1−p)(x−y)/t .
```
Thus on z∈[1/2,2],
```
|π−r|+|p−a| ≤ C (|z−z_*|+1/t),
    z_*=u/(u+1).
```
For the second term use a'(1−a')≤h+|a'−r|, since the map v↦v(1−v) is 1-Lipschitz. No sign or appearance order of the overrepresented label is assumed in this drift estimate. If h≤C_0/t, both before and after h are O(1/t) and the change of Φ is O(1/t²). When Φ=0 the gradient vanishes, so its Taylor change is also O(1/t²).

For completeness the corrected-exponential argument is identical in structure to the prior proof. For z∈[1/2,2] the log W-ratio mass is at most −c(z−z_*)² by weighted AM–GM and the scalar curvature calculation there. Linearize Φ at each step using its bounded Hessian, and use Hoeffding for the Bernoulli(π) branch in the empirical-coordinate increment (Z−r)/(u+1). The budget increment (p−a)/(t+1) is deterministic. The bound on the gradient and the drift give a term C b sqrt(Φ)(|z−z_*|+1/t)/t when tilting the energy with b. Complete the square against the negative log mass and include the Hoeffding variance term. The result is at most C(b+b²Φ)/t². For z outside the interval the log mass is at most a fixed negative constant, absorbing the worst linear perturbation if b≤c t; in the small h or zero-gradient cases use the deterministic quadratic error directly. Set b_s=c s and 1/b_(t+1)−1/b_t=C'/(t+1)² to absorb the b²Φ term, then remove the deterministic factor exp(C'' Σ b_(t+1)/(t+1)²), which is bounded. Since r_s≤1/(s−rho), the initial energy tilt costs only a constant. Optional sampling therefore yields
```
E[1_first=s W_τ exp(c s Φ(r_τ,a_τ))] ≤ C w_s,
    w_s=E[1_first=s W_s],
```
for any genuine τ≥s bounded by n (use max(s,τ) and discard ineligible paths if needed). The estimate handles arbitrary entries and exits from either high-disparity region.

## Critical upper across all regular paths

Choose rho=1/log(en). The old introduction bounds w_s≤C and Σ_s w_s≤C log(en) hold with the success label named as the second label; for clarity one obtains them separately on each possible first-label prefix using its forced-common likelihood, exactly as in the prior proof. At regular paths with both counts positive,
```
exp(D_t)/W_t ≤ C sqrt(t h)
```
because the shifted factorial estimate supplies A^(-rho) k^rho≤e, and k/(k−rho)≤2.

If either label's empirical count is at least eight times its budget, then |a−r|≥h/2. For k≥8A the shift lowers the empirical fraction only by a constant factor, so r≥k/(2t)≥4a. For l≥8B one has 1−a≤(l/t)/8≤(1−r)/8. In both cases χ=1, hence Φ=h². Maximizing sqrt(h) exp(−c s h²) gives O(s^(-1/4)). Use the weighted potential at τ and the payoff factor sqrt(n), and sum w_s s^(-1/4). The bound O(log^(3/4)(en)) follows by the per-time cap up to log(en) and the total mass cap afterward.

If neither count exceeds eight times its budget, there is a simpler fixed likelihood grid. The maximal-count pivot's ratio lies between 1/2 and 8; all positive relative logits of the other cell are bounded by log 16. Negative logits may be large, but use a mesh of size O(1/sqrt n) in exp(λ/2), including a cutoff for the zero cell. The exact loss is bounded because the other count equals its budget times the pivot ratio times exp λ and the prefactor is at most 8n. This gives O(sqrt n) vectors, each dominated by a likelihood-ratio martingale sampled once at τ. This sector is lower order. Paths with only one observed label contribute at most two in total: for each constant word use its normalized forced-prefix likelihood, which dominates its exp(D_t) by AM–GM on the predicted probabilities, and sample once at τ. Thus the global regular critical upper is O(sqrt n log^(3/4)n). The earlier polynomial-band construction attains it.

Conditional vertex rounding preserves the realized budget, its regular-sector indicator and the original τ. The untruncated convex payoff exp(D_τ) with the indicator fixed by the original path transfers this upper to adapted [0,1] observations. It is not necessary to transfer any orientation event or cutoff payoff.

## Sharp polynomial-band crossover

The lower for all T≥n^σ is in the [regular boost report](RANDOM-BUDGET-REGULAR-BOOST-LOWER.md). For the new upper, retain n^α≤A_n≤n^β at deterministic n, referring now to the designated success budget, regardless of orientation. Both budgets are ≥1 for large n. On paths with both counts present, use the appropriate second-label shifted potential W, which is a nonnegative supermartingale even without any energy tilt. Its payoff ratio is at most C sqrt(k), where k is the designated success count, because the symmetric square-root factor sqrt(k(n−k)/(n−rho)) is at most C sqrt(k); the shifted budget of either label stays ≥1 at evaluation.

Uniformly in k on this budget band,
```
sqrt(k) exp(−D_n/T) ≤ C_(β,σ) sqrt(T/log n).
```
For k≤n^((β+σ)/2) the square root alone suffices because T≥n^σ. Above that threshold, A_n≤n^β implies log(k/A_n)≥(σ−β)log n/2, and the complement log term is bounded below by −k, giving D_n≥c_(β,σ) k log n for large n. Optimize the resulting exponential times sqrt(k). Summing W expectations via the total introduction cap O(log n) now gives O(sqrt(T log n)), plus the constant-word endpoints. Combine with the sharp critical regular upper for the other cap. This upper only transfers the final untruncated band expectation by conditional rounding.

## Exact orientation controls

140,757 rational fixtures for each orientation check the strong-overrepresentation inequality against the shifted empirical fraction and h. They corroborate the algebra, not the analytic probability proof.

```js
let highRare=0,highCommon=0;
for(let t=2n;t<=180n;t++)for(let k=1n;k<t;k++)for(let F of [2n,5n,17n]){
 const d=F*t-1n, rn=F*k-1n, hn=rn*(d-rn);
 for(let an of [1n,4n,4n*t-4n,4n*t-1n, (k-1n)/2n,4n*t-(t-k)/2n]){
  if(an<0n||an>4n*t)continue;
  // a=an/(4t), r=rn/d. Test |a-r| >= (r(1-r))/2 under either strong ratio.
  const gap=an*d-4n*t*rn, ab=gap>=0n?gap:-gap;
  if(4n*k>=8n*an){if(2n*ab*d<4n*t*hn)throw Error("rare orientation"); highRare++}
  if(4n*(t-k)>=8n*(4n*t-an)){if(2n*ab*d<4n*t*hn)throw Error("common orientation");highCommon++}
 }
}
console.log({highRare,highCommon});
```
