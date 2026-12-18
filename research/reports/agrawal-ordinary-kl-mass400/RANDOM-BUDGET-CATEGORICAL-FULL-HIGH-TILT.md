# Exact unrestricted high-tilt crossover for adaptive categorical KL

Written proof, not Lean-verified or independently reviewed; no priority claim. In every fixed dimension d=h+1, with T=(1−s)^−1 and Q=min(n,T/n), the [near-vertex high-tilt orders](RANDOM-BUDGET-CATEGORICAL-SPARSE-HIGH-TILT.md) now hold **without any budget restriction**, uniformly for T≥n^(3/2) through the endpoint s=1:
```
terminal and genuine stopping:
  n^(5h/4)                        h≤3
  n⁵ [1+log(Q/sqrt n)]            h=4
  n^(h+1) Q^(h/2−2)              h≥5

hindsight maximum:
  n^(7/4)                         h=1
  n³ [1+log(Q/sqrt n)]            h=2
  n^(h+1) Q^(h/2−1)              h≥3.
```
Here each displayed order is up to constants depending only on d. The lower already holds on the near-vertex sector and the true-stop lower is attained at deterministic time n. The new upper combines budget-dependent first-arrival costs with the [leading-ratio energy](RANDOM-BUDGET-CATEGORICAL-MIXED-RATIO-ENERGY.md).

## Charge every small-budget label at its finite-tilt cost

At a mixed evaluation designate c≥2 regular labels with budgets a≥1, and r=d−c rare labels with budgets a≤1. Work with categorical outcomes. For a positive rare count in a dyadic block [K_i,2K_i), give it the fixed fractional shift rho_i=min(1/2,K_i/(4T)) in the [joint active-label potential W](RANDOM-BUDGET-CATEGORICAL-CRITICAL-ALL-DIMENSIONS.md). At each evaluated state the shift factor contributed by rare labels is at most exp((D+n)/(4T)), by the nonnegative Poisson decomposition as in the sparse high-tilt report. The tilt damping exp(−D/T) absorbs that factor at a bounded cost. Neither the normalized scalar old-step mass bound nor the ratio energy needs equal shifts. The first-appearance charge of such a rare label is bounded individually by one and in total by O(min(n,T/K_i)): its budget at first appearance cannot exceed one, and use the integral of x^(rho_i−1). When summing a rare label's contribution over all its dyadic blocks the square-root payoff factor gives
```
Σ_(K_i≤B) sqrt(K_i) min(n,T/K_i) ≤ C n sqrt(min(B,Q)).
```
All conditional estimates are valid also at a genuine stop bounded by n. For s=1 take the previously proved critical orders, or use monotone convergence and the uniform finite-tilt estimates.

## At least three regular budgets

Use shift min(1/2,1/log(en)) on each regular label, so its introduction costs O(L), L=log(en), and its shift payoff factor is bounded. The common square-root denominator sqrt(t) removes one square-root factor: on each evaluated history the product of all observed regular sqrt(k_i) divided by sqrt(t) is at most n^((c−1)/2) if any regular is observed. If none is observed, the stronger universal inequality 1/sqrt(t)≤1 gives the same upper since c≥1. Sum rare dyadic factors as above at B=n. For a stop get at most
```
C_d n^(r+(c−1)/2) Q^(r/2) L^c.
```
We did not need to save the first possible charge here. For hindsight sum over deterministic evaluation times and add one factor n. For h≥5 the terminal ratio of this bound to the stated target is at most C_d n^(-(c+1)/2) Q^((5−c)/2) L^c, which is bounded for c≥3 and sqrt n≤Q≤n. For h≤4 instead bound by substituting Q=n; there is at least a power of n to absorb the logarithms. For hindsight when h≥3 the analogous ratio is n^((1−c)/2) Q^((3−c)/2)L^c, again bounded. The remaining smaller h with c≥3 is h=2, where the bound is lower order than n³. This covers also all-regular evaluations.

## Two regular budgets, easy first-arrival branches

If a rare label occurs first, its first arrival at time one has expected W mass O(1), and its observed count's square-root factor can be summed up to sqrt n with no further appearance charge. Relative to the product bound with r rare factors n sqrt Q this costs a factor at most sqrt(n)/(n sqrt Q)≤n^(−1/2). It absorbs both regular logarithms. If the first label b is regular and the other regular c never appears by evaluation, there is no later regular appearance charge. Otherwise split on the introduction budget of c: if above one use its negative shift −1/2, and if at most one but c is not strongly overrepresented at evaluation use shift 1/2. Exactly as in the critical proof these are constant first-stage charges, with regular payoff coefficient O(sqrt n) after the common denominator. They can be used together with the small positive rare shifts above, since the active sum u≥t/2 and all active exponents are positive. Thus these easy branches are bounded at a true stop by
```
C_d n^r Q^(r/2) sqrt(n).
```
One factor n suffices for their maxima. Without any logarithmic loss these orders fit the desired laws also in c=2 (check Q≤n, and h=r+1). For h=1 the independent full binary crossover already applies.

## Two regular budgets, strongly overrepresented later introduction

It remains that b is the first label, c starts with budget at most one and has k_c≥8a_c at evaluation. Give c a shift min(1/2,1/L) and put no shift on b. Fix the earliest non-b first appearance j and bound each non-b count in a dyadic block with maximum B. In the [leading-ratio energy](RANDOM-BUDGET-CATEGORICAL-MIXED-RATIO-ENERGY.md) the clock is the unshifted baseline count k_b, and the old-branch conditional mean/variance calculations only use its own jump ratio π_b. With our modified shifts that jump ratio is still exactly k_b p_b/[z(a_b+p_b)], and u≥t/2. Thus the same scalar mass curvature, and the same count-clock correction, apply. Initial ratio a_b/k_b≤1+1/(j−1), and final deficit a_b−k_b≥7K/8−r for total non-b count K. The energy gives penalty exp(−c_d j B²/n²) at evaluation, changing constants for bounded B. It multiplies each later introduction cost only by a bounded factor. This penalty and rare tilt damping are separate: the latter has already absorbed all rare shifts without spending any of the ratio energy.

If the first non-b label at j is c, its fixed-time first-arrival charge is O(1), all r rare stages remain, and the product of block sums at fixed B costs
```
C_d sqrt(B) [n sqrt(min(B,Q))]^r
```
before the energy; for c sum its square-root factor with no further stage charge. If the first non-b label was rare, fix the identity in the finite partition. Its fixed-time cap again costs O(1), while c has a remaining O(L) stage charge. Bound the factor by C_d B L [n sqrt(min(B,Q))]^(r−1). This is no more than the preceding display up to constants since L sqrt(B)/(n sqrt(min(B,Q)))≤C for B≤n and Q≥sqrt n. These bounds only become smaller when some of the allowed rare labels never appear, since every factor n sqrt(min(B,Q)) is at least one. At each B sum j, gaining min(n,n²/B²), exactly the same terminal block expression as for h=r+1 in the sharp sparse upper.

For hindsight charge each evaluated K to the first genuine hit of non-b count at least K with both regular budgets at least one. The score changes by at most r between this hit and evaluation at the same K, by the time monotonicity and the per-budget derivative bounds in the ratio-energy report. Since the tilt is nonnegative and at most one, the exponential payoff loses at most e^r. The initial order and eligible budgets still match at the hit, and no future condition is used in its upper estimate. At bounded small K one can simply sum over time: the stage costs bound this part by O_d(n^(r+1)L), lower order than the target even at Q=sqrt n when h≥2. Otherwise sum over possible total K values within the count blocks, at most O_d(B), so the mixed expression is again exactly the hindsight block expression from the sparse analysis. The same block sums give the required powers and both harmonic logarithms.

Finally sum over the finitely many budget sectors; the sparse case with only one regular label is already sharp. Times with no regular label have t<d and contribute only a fixed-d constant. Conditional vertex rounding applies to the untruncated full exponential payoff (and preserves any genuine stop). No assertion is made here for T<n^(3/2) outside the already covered regimes.
