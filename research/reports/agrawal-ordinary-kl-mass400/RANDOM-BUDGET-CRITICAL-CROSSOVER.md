# The joint subcritical-to-critical crossover for adaptive binary KL

Written proof, not Lean-verified or independently reviewed; no priority claim. Let G_n(s)=sup E exp(sD_n), where D_n is the empirical binary KL statistic against the realized sum of conditional means of n adapted [0,1]-valued observations. For sufficiently large n and **uniformly** for 0≤s<1, put T=(1−s)^−1, L=log(en), U=log(eL), x_0=log(L sqrt(U)). Then, up to absolute constant factors,
```
G_n(s) ≍
  (L sqrt(U))^s         if T≤x_0,
  L sqrt(T)             if x_0≤T≤L²,
  T                     if L²≤T≤n,
  sqrt(n T)             if n≤T≤n^(3/2),
  n^(5/4)               if n^(3/2)≤T.
```
All transitions match within constants. This settles the order across the joint crossover, rather than only the fixed-s or closest-to-critical endpoints. The case s=1 is the previous sharp terminal result.

## 1. Sparse truncated critical mass

Write M(x)=E[exp(D_n) 1_{D_n≤x}] for a particular process; bounds below are uniform. Vertex rounding suffices for the eventual untruncated moment comparison but not the truncation itself, whose payoff need not be convex. Therefore work with categorical Bernoulli data first, then transfer only the final untruncated bounds. Decompose the space into small A≤1, small n−A≤1 (reflection), and regular A,n−A≥1.

For A≤1 consider an observed count k in a dyadic block K≤k<2K, K≥1. The case k=0 has a bounded contribution. From
```
D_n ≥ k log(k/A)−k
```
one gets A≥a_0=exp(−x/K−1) on D_n≤x. The same inequality implies x≥K(log K−1) for K≥3 when this block is nonempty. The [critical gamma upper](RANDOM-BUDGET-CRITICAL-GAMMA-POTENTIAL.md) applied before summing first times gives the unrestricted block bound O(sqrt(K) min(n,n²/K²)); for K=1 just use O(n). This comes from summing the first-time penalty exp(−c(s−1)K²/n²) for fixed terminal k-block, with s here the first-hit time.

To use the cutoff, split the first hit according to its budget A_s relative to a_0, and let q_s be its step probability. For A_s≥a_0 use the original factorial normalization and ignore the first-time penalty. The pathwise sum of q_s/A_s over a_0≤A_s≤1 is at most 1+log(1/a_0): at most one crossing rectangle touches budgets below a_0, and the rest are bounded by the integral of 1/a. This also bounds the sum of expected first-hit initial weights after restricting to no earlier hit, by conditioning at s.

For A_s<a_0 use instead the shifted raw potential
```
J_t^(rho)=G_(1−rho)(k_t−1)/A_t^(k_t−rho),
G_(1−rho)(j)=∏_(ell=0)^(j−1)(1−rho+ell),   0<rho≤1/2 .
```
After the first hit, ordinary old-count transitions have weights bounded by (1−u)^(k−rho) and (k−rho)u(1−u)^(k−rho), u=q/(A+q) on the preceding state. This follows by taking the raw potential ratio, multiplying by actual next-outcome probabilities, and dropping a failure factor at most one. The gamma proof works unchanged with total positive weight k−rho instead of k: its logarithmic correction coefficient uses s'=R+1, K'=R+1−rho and s'−(s')²/(K'+1)≤1−rho, so uniform constants apply. The elementary discrete backend also applies on this shifted lattice: the telescoping factorial bounds are uniform for all initial residues 1−rho∈[1/2,1]. In particular the terminal positive coefficient relative to J^(rho) is at most a constant times k^(rho+1/2) exp(g_(n−1)(k−1)), multiplied by A_n^(-rho). This uses the same factorial comparison and g_n(k)−g_(n−1)(k−1)≤1; the factor k^rho follows by comparing the shifted product to the unshifted one using the two-sided finite-product estimates.

On the truncated event A_n^(-rho)≤a_0^(-rho). The sum of the early first-hit weights q_s A_s^(rho−1) is at most a_0^rho/rho, by the right-endpoint rectangles under a^(rho−1). These two powers cancel. Take rho=min(1/2,1/log(2K+2)), so (2K)^rho=O(1). Combining early and late yields O(sqrt(K)(1+x/K+log(2K))) for the block. Feasibility absorbs the logarithm in O((x+1)/K): for K≥8 use x≥K(log K−1), and for bounded K enlarge the constant. Consequently the small-budget truncated mass is at most a constant times
```
1 + Σ_(dyadic K≤n) sqrt(K) min(n,n²/K²,(x+1)/K)
 ≤ C min(n^(5/4),sqrt(n(x+1)),x+1).
```
For the three bounds separately (i) split at K=sqrt n, (ii) split at K=(x+1)/n with terms n sqrt K below and (x+1)/sqrt K above, and (iii) sum the decreasing dyadic series using only (x+1)/K. The reflection uses identical constants.

## 2. A regular-score grid that pays sqrt(x), not x

For A,n−A≥1 the [regular terminal estimate](RANDOM-BUDGET-CRITICAL-UPPER.md) is O(sqrt n L). To exploit D_n≤x, take the pivot of maximal count as in the [categorical rounding argument](RANDOM-BUDGET-CATEGORICAL-UPPER.md). For the one other label, with positive count k, the ideal relative tilt λ lies in [−2log n,2log n]. The within-pair curvature bound there gives
```
k min(λ²,|λ|) ≤ C D_n ≤ C x.
```
Round λ downward. The exact log-loss identity in that report gives loss at most k δ²/2 for δ≤0, since exp δ−1−δ≤δ²/2.

In the band |λ|≤1 use a signed geometric grid from 1/sqrt n to 1 with ratio 1+1/sqrt(x+1), and include 0 and the needed endpoints. Below 1/sqrt n use a downward point with error at most 1/sqrt n. For the band |λ|≥1 use spacing 1/sqrt(x+1) in sqrt(|λ|), rounding magnitudes downward for positives and upward for negatives, with the endpoints included. The latter gives |δ|≤3 sqrt(|λ|)/sqrt(x+1), again constant loss. A zero count uses tilt −2log n, with loss at most nρ_p exp(−2log n)≤1 where ρ_p is the pivot count-to-budget ratio. There are O(sqrt(x+1) L) tilt vectors including both pivots, each with expected exponential dual at most one. No sum over visited score shells is needed. Thus the cumulative truncated mass obeys
```
M(x) ≤ C [min(n^(5/4),sqrt(n(x+1)),x+1)
               + L sqrt(1+min(n,x))].
```
Only when integrating may this bound be used for general simplex observations, via convex rounding of exp(sD_n) itself as noted above.

## 3. Integrate the upper bound

Tonelli gives E exp((1−η)D_n)=η∫_(0)^∞ e^(−ηx) M(x) dx. The random integration variable under ηe^(−ηx) has mean T=η^−1. Apply Jensen separately to each cap in the minimum and to the regular square root to obtain an upper of order
```
min(n^(5/4),sqrt(n(T+1)),T+1) + L sqrt(1+min(n,T)).
```
This gives all stated upper bounds for T≥x_0. When T≤x_0, split the integral at x_0. Below it use M(x)≤e^x to get O(e^((1−η)x_0)), uniformly since 1−η≥1/2. Above it use M(x)≤C(x+1+L sqrt(x+1)); the exponential tail integral is at most C e^(−ηx_0)(x_0+1+T+L sqrt(x_0+1+T)). This is O((L sqrt U)^(1−η)), since x_0 and U are comparable. This proves the first upper regime for s≥1/2 without constants depending on s. For 0≤s<1/2 use E exp(sD)≤(E exp(D/2))^(2s) by Jensen for the concave power 2s, which gives the same uniform bound.

## 4. Lower at moderate tilts, with a relative Poisson comparison

The [finite sparse lower policy](RANDOM-BUDGET-CRITICAL-WINDOW.md) already gives c min(n^(5/4),sqrt(nT),T) uniformly for 1/2≤s<1. It remains to match the regular contribution for 1≤T≤L².

Use sparse Bernoulli blocks of size m=ceil(n^(2/3)) and rate 1/m, B=floor(n/m) blocks. At the first retained crossing after block b≥J=floor(sqrt B), stop and pad zeros. Let x=max(T,x_0), u=sqrt(2x). The [Gaussian grid second-moment argument](RANDOM-BUDGET-ANYTIME-CLASS-TEST.md) on [log J+1,log B−1] with level u+3/u² gives probability at least c min(1,L sqrt(x) exp(−x)). The Brownian-to-Poisson coupling uses [Komlós–Major–Tusnády I, Theorem 1(ii)](https://www.renyi.hu/~major/articles/KMT1.pdf): choose its remainder parameter proportional to x, giving uniform error C(log B+x) on integer partial sums except on O(exp(−3x)) probability. Dividing by sqrt J makes this error ≤u^−2 for all x_0≤x≤L² and large n. Rounding grid times down to integers costs another u^−2 except on O(u² log B exp(−c J/u⁴)), by the exact Gaussian variance bound as in the class test. Both error probabilities are negligible relative to the displayed crossing probability. Thus the centered iid Poisson(1) block walk crosses u at an integer retained index with that probability order from below.

A total variation error of a sparse Poisson approximation would be too large for x≈L². Instead compare pointwise block likelihoods. For k≤m/2 the Bin(m,1/m) mass divided by the Poisson(1) mass is
```
e (1−1/m)^(m−k) ∏_(j=0)^(k−1)(1−j/m)
 ≥ exp(−C(1+k²)/m).
```
This follows by the elementary lower log bounds. On all words with counts bounded by H=ceil(L²), the product of the ratios over B blocks is at least exp(−CB(1+H²)/m)=1−o(1). Under the Poisson product law the chance that a block count exceeds H is at most B(e/H)^H=o(exp(−2L²)), by the scalar Poisson exponential bound. Thus discarding these words and transferring by the uniform relative comparison preserves a constant proportion of the rare crossing probability, simultaneously for the entire threshold range.

On the crossing at block b the Bernoulli count K≥b+sqrt(b)u and its budget is b, including after padding. The nonnegative complementary Poisson score may be dropped, so D_n≥g(K,b)≥u²/[2(1+u/sqrt b)]=x−o(1), uniformly since b≥J and u=O(L). The lower moment is at least a constant times min(e^(s x), L sqrt(x)e^(-(1−s)x)). If T≤x_0 this is Ω((L sqrt U)^s); if x_0≤T≤L² it is Ω(L sqrt T), since x=T and ηT=1. Together these prove the crossover. All proofs concern the terminal moment, even though the lower policy uses a genuine bounded time to choose when it stops collecting observations.

## Exact auxiliary controls

The integer checks cover 49,599 shifted cancellation coefficients and 500,500 right-endpoint rectangle comparisons at rho=1/2 on rational squared-budget intervals. The general real inequalities and stochastic bounds are proved above.

```js
let shift=0,budget=0;
for(let r=0n;r<=500n;r++)for(let d=2n;d<=100n;d++){
 const s=r+1n, kPlus1=(r+2n)*d-1n;
 if((s*d)*kPlus1-s*s*d*d > kPlus1*(d-1n))throw Error("shifted coefficient");
 shift++;
}
for(let a=0n;a<=1000n;a++)for(let b=a+1n;b<=1000n;b++){
 // For q=b^2-a^2, the right endpoint rectangle for t^{-1/2}
 // is at most the exact integral from a^2 to b^2.
 if(b*b-a*a>2n*b*(b-a))throw Error("budget partition");
 budget++;
}
console.log({shift,budget});
```
