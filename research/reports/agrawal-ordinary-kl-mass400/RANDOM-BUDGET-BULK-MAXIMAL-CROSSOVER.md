# Sharp hindsight KL crossover at nondegenerate cumulative budgets

Written proof, not Lean-verified or independently reviewed; no priority claim. Fix 0<ε≤1/2. For arbitrary adapted binary observations X_t∈[0,1], retain the scores D_t at times with εt≤A_t≤(1−ε)t and set M_bulk to their maximum with zero included. The worst moment E exp(s M_bulk), uniformly over 0≤s≤1, obeys
```
Θ_ε(T (L sqrt U)^s)        for 1≤T≤x_0,
Θ_ε(T^(3/2) log(en/T))     for x_0≤T≤n,
Θ_ε(n^(3/2))              for T≥n.
```
Here T=(1−s)^−1 (infinite at s=1), L=log(en), U=log(eL), x_0=log(L sqrt U). Constants may depend on ε, not n or s. Only the sampled cumulative budget is constrained, not individual conditional probabilities. Fair iid coins give all matching lower bounds. The unrestricted adaptive critical maximum is larger, Θ(n^(7/4)), via the [sparse sector](RANDOM-BUDGET-CRITICAL-GAMMA-POTENTIAL.md); the remaining intermediate gap is localized to times where the smaller budget exceeds one but its fraction can approach zero.

## A short grid despite unbounded negative logits

Use categorical Bernoulli data first. On a shell y≤D_t<y+1 with y≥1, take a maximal-count pivot, and write q≤1/2 and α∈[ε,1−ε] for the empirical and budget fractions of the other cell. Its ideal relative logit is λ=logit(q)−logit(α), or −infinity at q=0. The corresponding dual F_t has optimum D_t; any fixed exp(F_t) is dominated pointwise over time by a predictable likelihood-ratio martingale, by Jensen on the budgets.

For finite |λ|≤1, the tilted probability along the entire segment from zero to λ remains in a compact subinterval of (0,1) depending only on ε. The curvature bound at most t/4, its lower bound c_ε t, and the zero slope at the optimum imply c'_ε t λ²≤D_t≤t λ²/8. Use signed geometric grids of magnitudes from sqrt(8y/n) to 1 with ratio 1+1/sqrt(y+1); include endpoints and omit an empty interval. Rounding downward loses at most C_ε by the curvature upper and t λ²=O_ε(y+1). The number of points is O(sqrt(y+1)[1+log^+(n/(y+1))]).

When |λ|≥1, including q=0, we have t=O_ε(y+1). Indeed, odds multipliers ≥e or ≤e^(-1) separate q and α by at least ε²/2: the gaps for multipliers 2 and 1/2 are α(1−α)/(1+α) and α(1−α)/(2−α). The information is at least 2(q−α)² by integrating the second derivative in q (at least 4), with endpoints by continuity. Positive λ is bounded by log((1−ε)/ε) because q≤1/2. A uniform grid with mesh 1/sqrt(y+1) over the positive band has O_ε(sqrt(y+1)) points and loses O_ε(1) by the curvature upper.

For λ≤−1 use u=exp(λ/2). Put k=tq and ρ=(t−k)/(t(1−α)), the pivot ratio. For k>0, k=tα ρ u²≤C_ε t u² and u≥c_ε/sqrt(y+1). Use mesh c'_ε/sqrt(y+1) in u, sufficiently small and including the first positive point. Round down to u'>0, then u'≥u/2 and the downward logit error is |δ|=2 log(u/u')≤4|u−u'|/u. The exact [dual loss](RANDOM-BUDGET-CATEGORICAL-UPPER.md) is at most kδ²/2, bounded by C_ε t/(y+1). At k=0 take the first positive u'; the added normalization cost is at most tα ρ (u')²=O_ε(1). This uses only O_ε(sqrt(y+1)) points despite the unbounded negative ideal logit.

Try both predetermined pivot identities. Altogether the grid has O_ε(sqrt(y+1)[1+log^+(n/(y+1))]) vectors. Ville for each fixed vector, followed by summing the geometrically decaying shells, gives
```
P(M_bulk≥x) ≤ C_ε sqrt(x+1)[1+log^+(n/(x+1))] exp(−x),  x≥1.
```
This removes the sqrt(log n) term in the earlier regular upper: the bounded positive branch and exponentially spaced negative branch no longer need a long large-logit grid. The score also never exceeds n log(1/ε), by maximizing the binary information in q at the two endpoints.

## Integrate, then use the fair lower

Integrate s exp(sx) times the tail. For T≤x_0 split at x_0, use probability at most one below it and log factor at most L above it; since x_0≈U the upper is O_ε(T (L sqrt U)^s). For s≤1/2 use concave powering from s=1/2 and T≤2. For x_0≤T≤n use log^+(n/(x+1))≤log^+(n/T)+log^+(T/(x+1)) and change variables on scale T; the latter logarithmic term has a finite exponential weighted integral against sqrt(x+1). This gives O_ε(T^(3/2) log(en/T)). For T≥n integrate only to n log(1/ε), giving O_ε(n^(3/2)) even at s=1. Transfer to arbitrary adapted [0,1] observations by conditional vertex rounding of the untruncated maximum payoff, with the subset of times fixed by the original budget path. No tail-indicator convexity is assumed.

For the lower all times are eligible with iid fair coins. The [direct fair-coin crossing](RANDOM-BUDGET-FAIR-COIN-MAXIMAL.md) gives c min(1,sqrt(x) log(en/x) exp(−x)) for x≤c' n, from the same law for every x. Integrate over [x_0,x_0+T] in the first regime or [T,2T] in the second, when s≥1/2 and T≤c'n/2. For smaller s a single crossing at x_0 suffices. Above c'n/2 use monotonicity and the lower Ω(n^(3/2)) at that endpoint. This matches the second formula for T comparable to n and the critical regime beyond n.

## Critical genuine stopping in any fixed dimension

For a fixed d and ε≤1/d, restrict to sampled times where every predictable budget fraction is at least ε. At any bounded stopping time τ≤n the worst critical expectation E[exp(D_τ) 1_bulk] is Θ_(d,ε)(n^((d−1)/2)), matching the deterministic terminal case. To prove the upper, use the largest empirical count as pivot. Each nonpivot relative logit is at most log(1/ε) (its count is at most the pivot count and the budget ratio is at most 1/ε). On bounded logits, round downward in steps 1/sqrt n. For large negative logits use the mesh O_ε(1/sqrt n) in exp(λ/2) from the binary proof, substituting t≤n for the shell bound; the exact multiple-coordinate log-loss inequality adds the coordinate losses. Include the zero-cell lower endpoint. This produces O_(d,ε)(n^((d−1)/2)) predetermined tilt vectors and each exponential likelihood has expected value at most one when sampled once at τ. For the lower use iid uniform categories at τ=n. The n^(d−1) integer count vectors in a fixed small interior box around uniform (choose d−1 counts and determine the last) each contribute Θ_d(n^(-(d−1)/2)) after multiplying their multinomial probability by exp(D_n), by Stirling or the finite-product estimate. The bulk fraction requirement holds deterministically for this process. No general d-dimensional maximal lower is asserted here.

## Exact auxiliary checks

Integer controls verify both rational odds-gap bounds over 604,450 fractions each. Grid loss and probability estimates are analytic.

```js
let negative=0,positive=0;
for(let den=2n;den<=1100n;den++)for(let num=1n;num<den;num++){
 // alpha-q at odds multiplier 1/2: alpha(1-alpha)/(2-alpha).
 // q-alpha at odds multiplier 2: alpha(1-alpha)/(1+alpha).
 // Each bound is at least alpha(1-alpha)/2 by positive denominators.
 const g=num*(den-num), minusDen=den*(2n*den-num), plusDen=den*(den+num);
 if(g*2n*den*den<g*minusDen||g*2n*den*den<g*plusDen)throw Error("odds gap");
 negative++;positive++;
}
console.log({negative,positive});
```
