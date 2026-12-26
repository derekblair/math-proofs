# Sharp critical moments for adaptive Poisson deviance without a baseline term

Written proof, not Lean-verified or independently reviewed. No priority claim. Let X_t be adapted h-vectors with X_{t,i}≥0 and Σ_i X_{t,i}≤1. Let S_{t,i} be their sums and A_{t,i} the sums of their conditional means. Set
```
P_t = Σ_(i=1)^h g(S_{t,i},A_{t,i}),   g(k,a)=k log(k/a)−k+a .
```
This is half the usual Poisson deviance, but the observations need not be Poisson and their cumulative conditional means can be random. The unused coordinate 0 is not scored. For fixed h, with the supremum over such processes:
- Terminal and genuine bounded stopping moments at the critical tilt are exactly Θ_h(n^(5h/4)) for h≤4.
- The critical running-maximum moment is exactly Θ(n^(7/4)) for h=1 and **Θ(n³)** for h=2.
- When restricted to the sector A_{t,i}≤1 for all tracked i at the evaluated time, terminal/stopped Θ_h(n^(5h/4)) and maximal Θ_h(n^(5h/4+1/2)) hold for every fixed h.
- In general there are upper bounds O_h(n^max(5h/4,3h/2−1)) for terminal/stopped and O_h(n^max(5h/4+1/2,3h/2)) for the maximum, and the sparse-sector lower bounds also apply without restriction.

Thus for two tracked labels the running-max order has no logarithm, whereas scoring the complementary baseline too raises it to Θ(n³ log n) already in the near-vertex sector by the [sparse urn proof](RANDOM-BUDGET-CRITICAL-POLYA-LOWER.md). This difference does not change any of the earlier full categorical bounds.

## Vertex rounding and the rare sector

Append X_{t,0}=1−Σ_i X_{t,i} and apply [conditional vertex rounding](RANDOM-BUDGET-VERTEX-ROUNDING.md). It preserves the path of predictable budgets; fixed-budget payoffs exp(P_t), their sector contributions and their running maximum are convex in the appropriately concatenated counts. The same comparison applies at a true original stopping time. It suffices to consider categorical draws with one unscored baseline.

On a rare-only sector, factor exp(A_1+…+A_h)≤e^h out of the payoff. The remainder is ∏_{i:k_i>0} k_i^k_i exp(−k_i)/A_i^k_i. For a fixed first-appearance schedule with v distinct rare labels, the normalized factorial budget potential J=∏_{i:k_i>0}(k_i−1)!/A_i^k_i has stay and old-increment weights bounded by B and Bz, where z=Σ k_i x_i, x_i=p_i/(A_i+p_i), B=∏(1−x_i)^k_i≤exp(−z), and the budgets in these formulas are the previously accumulated ones. First-appearance weights are at most 1. After a tilt θ≥0 for each old increment the ordinary mass is bounded by
```
exp(−z)(1+z exp θ) ≤ exp(θ−1+exp(−θ)) ≤ exp(θ²/2).
```
Maximize over z≥0 for the first inequality. The second follows by differentiating twice the difference between the two exponents, which has zero value and slope at zero.

Killing nonmatching branches and removing a deterministic exp(nθ²/2) factor bounds the normalized contribution at old count R≥u by exp(−u²/(2n)), with θ=u/n. More precisely use the cumulative factor over the actual number of ordinary steps, so this argument also works at any bounded stopping time after the first appearance, on paths matching the schedule up to that time. If the first arrival is later than the tested stopping time, that path is not in this schedule's contribution. The normalization starts with expectation at most one. The terminal coefficient relative to J is at most C_h(R+1)^(v/2) by the [elementary factorial estimate](RANDOM-BUDGET-CRITICAL-ELEMENTARY-POTENTIAL.md); there is **no** exp(g_N(R)) factor. Tail integration gives O_h(n^(v/4)) per schedule. There are O_h(n^v) schedules. This proves the stopped and terminal sparse upper.

For the sparse running maximum, drop the bounded exp(Σ A_i) factor as above. The remaining payoff decreases between rare successes, since budgets increase at fixed counts. The all-zero case is bounded. At the Kth total rare hit, a fixed schedule with v labels has exactly R=K−v old increments. Apply the same stopped tilt with θ=R/n; the payoff contribution for that hit and schedule is bounded by C_h(R+1)^(v/2) exp(−R²/(2n)). Sum R and schedules for O_h(n^(5v/4+1/2)), then sum v up to h. This is an upper bound for the pathwise maximum, not an assumption that a rule can choose its maximizing hit in real time.

Matching terminal lower: use h independent sparse phases with the [scalar Poisson critical lower](RANDOM-BUDGET-CATEGORICAL-LOWER.md). For the maximal lower use h−1 such terminal phases followed by the [binary disjoint-prefix maximal policy](RANDOM-BUDGET-CRITICAL-MAXIMUM.md). That last proof holds for the Poisson score itself, as on a positive-count hit exp(g(k,a))≥(k−1)!a^(−k) · k^k exp(−k)/(k−1)!. The earlier phase scores stay fixed during the last phase because both their counts and their predictable probabilities are then constant or zero as appropriate. Multiplication of expectations is justified by independent phase random bits. All these policies allow the budgets to tend to zero uniformly at fixed n, so the scored contributions are inside the rare-only sector. The terminal lower also lower-bounds the true stopping supremum, using the deterministic end.

## Regular sectors and the one-coordinate sign gain

At the evaluated time let R be the set of r rare tracked labels with A_i≤1, and C the c=h−r regular tracked labels. The fixed grid for a Poisson dual given in [the mixed-budget argument](RANDOM-BUDGET-CRITICAL-MIXED.md) approximates their scores up to O_h(1). There are O_h((sqrt n (1+log n))^c) vectors. Negative logits including zero-count endpoints require only O(sqrt n) points: round exp(λ/2) downward in steps 1/ceil(sqrt n). Positive logits use spacing 1/ceil(sqrt n) in λ up to log n. This grid works uniformly for any actual sampled time t≤n.

For a fixed vector λ define L=exp(Σ_C (λ_i K_i−A_i(exp λ_i−1))) and multiply the rare factorial potential by L. With q the sum of the next rare probabilities and S=p_0+Σ_C p_i exp λ_i, the ordinary total is bounded by exp(1−q−S) B(S+z)≤1. A required new appearance costs at most e. The unused baseline is included in S with tilt zero. These are exactly the same mixed transitions as before, and they apply at a fixed time or at one bounded stopping time after correction by the factor e per required new appearance. The rare terminal multiplier is O_h(n^(r/2)). Summing schedules costs O_h(n^r); the grid then bounds fixed/stopped expectation by O_h(n^(3r/2+c/2)(1+log n)^c). For the maximum in this sector we may sum fixed-time upper bounds for t≤n, costing a factor n. When c≥2, the extra powers of log are absorbed in the strict polynomial gap from the largest mixed exponents (3h/2−1 fixed/stopped and 3h/2 maximal). All-regular sectors use the same bound with r=0.

The last case is one regular label, c=1. For nonpositive λ use the negative grid of size O(sqrt n), avoiding the logarithm. For positive λ a stronger bound is available precisely because the baseline is **unscored**: u=S+q−1=p_i(exp λ−1)≥0. Thus the ordinary old-count tilted mass satisfies
```
exp(1−q−S) B(S+z exp θ)
 = exp(−u) B(1−q+u+z exp θ)
 ≤ B(1+z exp θ).
```
Here exp(u)≥1+u and (1+u)(1+v)≥1+u+v for v≥0. Each new rare appearance now costs at most 1. Therefore the rare-sector sub-Gaussian bound with all regular factors incorporated gives O_h(n^(5r/4)) fixed/stopped for each λ, instead of O_h(n^(3r/2)). The positive grid and, for the maximum only, summing times give O_h(n^(5(h−1)/4+1/2)(1+log n)) and O_h(n^(5(h−1)/4+3/2)(1+log n)), respectively. These are smaller than the rare-only rates by a polynomial factor asymptotically. Combining the signs and sectors proves the unrestricted upper statements. This sign improvement cannot simply be used for the full categorical KL, where the baseline also carries an optimized logit and u need not be nonnegative.

## Exact sign identity control

The rational multiplier inequality used in the positive tilt reduction was also independently exercised on 251,001 grid pairs:
```js
let checked=0;
for(let a=0n;a<=500n;a++)for(let b=0n;b<=500n;b++){
  // u=a/17, v=b/19.
  if((17n+a)*(19n+b)<17n*19n+a*19n+b*17n)throw Error("positive tilt");
  checked++;
}
console.log(checked);
```
