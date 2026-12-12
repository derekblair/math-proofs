# The complete terminal and genuine-stopping categorical KL crossover

Written proof, not Lean-verified or independently reviewed; no priority claim. In every fixed dimension d=h+1 let G(n,s) be the worst E exp(sD_n) and S(n,s) the corresponding worst value at a genuine bounded stop. Put T=(1−s)^−1, L=log(en), U=log(eL), X=h log(L sqrt U). Then G and S have the same sharp order uniformly over 0≤s≤1:
```
 (L sqrt U)^(h s)             for 1≤T≤X,
 L^h T^(h/2)                  for X≤T≤L²,
 T^h                          for L²≤T≤n,
 (n T)^(h/2)                  for n≤T≤n^(3/2),
 high-tilt profile            for T≥n^(3/2).
```
The high-tilt profile is n^(5h/4) for h≤3, n⁵[1+log(Q/sqrt n)] for h=4, and n^(h+1)Q^(h/2−2) for h≥5, with Q=min(n,T/n). At s=1 take Q=n. Bounds are up to constants depending only on d; threshold overlaps at bounded n are harmless. No claim is made here for the multivariate hindsight moment outside its known regimes.

The [earlier categorical crossover](RANDOM-BUDGET-CATEGORICAL-CROSSOVER.md) left a logarithmic-sized interval around T=n. The new upper closes it using the same joint active-label potential for both sparse and regular labels. No additional gamma term or regular tilt grid is needed for this interval.

## Upper for n≤T≤n^(3/2)

For each evaluation sector designate c≥1 regular labels with budgets at least one and r=d−c rare labels with budgets at most one. All cases with no regular label have t<d and cost only a constant. At a genuine τ≤n, for each positive rare count choose its dyadic block [K_i,2K_i), and take the fixed shift rho_i=min(1/2,K_i/(4T)). For regular labels use rho=min(1/2,1/log(en)). Apply the [joint normalized weight](RANDOM-BUDGET-CATEGORICAL-CRITICAL-ALL-DIMENSIONS.md): ordinary-step mass is at most one; the rare shift factors at the stop are absorbed by the tilt through Σ_rare k_i log(k_i/a_i)≤D+n and T≥n. Each positive rare label pays an integral first-arrival cost O(min(n,T/K_i)) and contributes sqrt(K_i) to the terminal factorial prefactor. Each regular label's stage costs O(L), and all the regular square roots after the common t^(-1/2) cost at most n^((c−1)/2). If no regular label is observed, the denominator alone and an empty regular product obey that bound.

For c=1 do not shift its unique regular label **if it is the first observed label**. It then costs O(1) at time one; there is no later regular stage. Summing the r=h rare block factors gives O((sqrt(nT))^h), since
```
Σ_(dyadic K≥1) sqrt(K) min(n,T/K) ≤ C sqrt(nT).
```
If a rare label is first instead, its first normalized mass at time one is bounded regardless of its chosen shift. Summing its square-root factors costs only O(sqrt n). This saves a factor sqrt T against the previous bound, more than enough to absorb the possible O(L) for the sole regular stage. The same argument includes histories where the designated regular label is never observed. All these changes use fixed offsets within the corresponding first-label partition.

For c≥2, even without saving any first stage the bound is at most
```
C_d (sqrt(nT))^r n^((c−1)/2) L^c.
```
Relative to (sqrt(nT))^h this is O_d(T^(-(c−1)/2)L^c), uniformly bounded for T≥n. The proof used only ordinary supermartingale mass and first-arrival charges; after the last required arrival it is sampled once at the original bounded stop. Summing the finitely many ordered arrival lists and sectors proves S(n,s)≤C_d (nT)^(h/2). The earlier independent rare-phase lower at deterministic n matches this throughout the interval.

## Other tilts and transfer to all adapted simplex data

For T≤n, use the earlier square-root tilt grid. For each predetermined tilt vector the likelihood is a nonnegative martingale or supermartingale; its expectation at any bounded stop τ≤n is still at most one. The deterministic likelihood rounding loss, maximal-count pivot, cutoff and grid cardinality all use only the realized counts and budgets at τ and the bound τ≤n. Therefore the same truncated critical-mass bound and its exponential integration give the same three low and moderate upper ranges, at a genuine bounded stop with no extra cost. The lower policies cited there already evaluate at n. No truncation payoff is used in vertex rounding.

For T≥n^(3/2), use the [unrestricted high-tilt theorem](RANDOM-BUDGET-CATEGORICAL-FULL-HIGH-TILT.md), which already holds at genuine stops and gives matching lower at n. Conditional vertex rounding transfers the final untruncated convex payoff with the original predictable budgets and stopping time held fixed. Thus all upper and lower ranges match for terminal and genuine stopping. This is an order statement, not equality of the two extremal values.
