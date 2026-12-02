# The binary critical crossover for stopped and running-maximum KL

Written proof, not Lean-verified or independently reviewed; no priority claim. Take the same adaptive binary score D_t, T=(1−s)^−1, L=log(en), U=log(eL), x_0=log(L sqrt U) as in the [terminal crossover](RANDOM-BUDGET-CRITICAL-CROSSOVER.md), with 0≤s<1. A genuine bounded stopping time τ≤n has exactly the same worst-case moment order as the deterministic terminal time across all five regimes. Taking the maximum in hindsight has a different order.

For the **sparse running maximum**, retain only times with A_t≤1 or t−A_t≤1, taking zero if no such time occurs. Its worst-case moment of exp(s max D_t) is uniformly
```
H_sparse(n,s) ≍ min(T^(3/2)/sqrt(log(eT)), n sqrt(T), n^(7/4)).
```
The full running maximum is sharp in the following ranges:
```
T (L sqrt U)^s      for 1≤T≤x_0,
L T^(3/2)           for x_0≤T≤L²,
n sqrt(T)           for n L²≤T≤n^(3/2),
n^(7/4)             for T≥n^(3/2).
```
The full intermediate range L²≤T≤n L² is not settled; the formulas are asymptotic for large n with absolute constants. The s=1 statement follows either from the earlier critical result or by monotone convergence.

## Genuine bounded stopping

For the cutoff argument in the terminal crossover, replace the terminal score by D_τ. At a first introduction s_0 use the original or fractional-offset gamma potential, stopped at max(s_0,τ), on paths that actually hit before τ. On the evaluated paths the gamma comparison uses N=τ−1≤n and gives the same exp(−c(s_0−1)(k−1)²/n²) timing penalty. The sparse cutoff still gives A_τ≥exp(−x/K−1) at D_τ≤x and count block [K,2K), independently of τ. Use the same first-prefix budget charges and sum over dyadic blocks. The regular tilt grid works at any τ≤n with n in the cutoff; the likelihood for each fixed vector is sampled once at a bounded stopping time. Thus the terminal truncated upper and its integral are unchanged. The lower uses τ=n. Conditional vertex rounding preserves the original τ for all adapted [0,1]-valued observations; only the untruncated exponential moment is transferred.

## Sparse maximum: charge individual hits under the cutoff

It suffices to work with categorical data and use convex pathwise vertex rounding after integration. On the A_t≤1 side, at t≥2 and fixed positive count k the score decreases with both the time and A_t, as in the [critical maximal proof](RANDOM-BUDGET-CRITICAL-MAXIMUM.md). Thus a positive sparse maximum is covered by the individual kth-success payoffs. When the sparse maximum is at most x, every such hit with budget at most one also has D_hit≤x. The zero-count cases are bounded except t=1, whose expectation is at most 2 even at the critical tilt. Reflect for the other side.

Fix a possible positive kth hit under the cutoff. Its contribution across first times is at most
```
C sqrt(k) min(n,n²/k²,(x+1)/k).
```
The first two caps follow by summing the first-time gamma penalty at the kth hit, using N=hit time−1≤n. For the last cap use the same early/late fractional first-prefix decomposition as in the terminal crossover at this hit, with a_0=exp(−x/k−1) and rho=min(1/2,1/log(2k+2)). Optional sampling uses the kth hit truncated to n; no hindsight-defined stopping time is needed. Feasibility k log k−k≤x absorbs the logarithmic charge as before. Summing the first two caps over all k gives O(n^(7/4)). With Y=x+1, the feasibility condition also implies k≤C Y/log(e+Y). Summing Y/sqrt k up to that count gives O(Y^(3/2)/sqrt(log(e+Y))). Finally split the sum at n²/Y, using Y/sqrt k below and n²/k^(3/2) above, to get O(n sqrt Y); if the split lies beyond n or below 1 use the corresponding single bound (or the critical cap). Thus the cumulative truncated sparse mass is at most the minimum of the three orders. Average against T^(-1) exp(−x/T). The logarithmic denominator behaves uniformly: for x≤T use monotonicity and for x>T replace its denominator by sqrt(log(e+T)) before integrating the 3/2 power. This proves the sparse upper.

## Sparse maximum: one finite policy matching the three caps

For T larger than an absolute constant and T≤n^(3/2), choose K to be a sufficiently small fixed constant times min(T/log(eT),n²/T), rounded down; bounded K can be handled by the trivial constant lower bound after adjusting constants. Put a=ceil(n/K) and I=floor(c T/K) with another suitably small positive constant c. Then I≈T/K, I≤n/8, I≤a² and K[I+log(K+2)]≤C T. Before the first success, give the sth step (1≤s≤I) probability δ 2^s, and stop trying if none occurs. If it occurs, with accumulated budget b_s, subsequently use the constant probability b_s/a until n. Take
```
δ=2^(-I) / [16(1+n/a)].
```
All paths have cumulative budget at most 1/8. So the product of actual failure factors is at least 7/8, also for any future-failure conditional product, and at each first time the normalized factor q_s/b_s is at least 1/2. This is a finite-scale policy.

After the first hit, at ordinary step count m and R old successes use A=a+m and k=R+1. The actual budget evolves as b_s(a+m)/a, so the denominator-update x is 1/(A+1). Under the factorial and gamma normalization, the old weighted success probability after dividing out the ordinary total is z=k/(A+1), since the relative hold factor is y=1−z. Precisely the ordinary mass is
```
B (1−x)^k = e (A/(A+1))^(A+1/2),
```
with B the previous gamma success ratio. Its product is bounded below by an absolute constant: its log lies between −1/[4A(A+1)] and zero, and these errors telescope. Removing the ordinary total leaves the exact Pólya law, a Bernoulli mixture with p distributed as Beta(1,a). Its probability of p in [1/a,1.1/a] is bounded below uniformly for a≥2.

For each s≤I and target R in [K/4,K/2], under that mixture the target is hit at some m between n/16 and n−s with probability bounded below. Conditional on such p, Chebyshev at the two deterministic endpoints gives this uniformly for sufficiently large K, since the first mean is below K/10 and the final mean is above 3K/4; harmless rounding is absorbed. At that hit compare the gamma horizon A=m+a to N=hit time−1=m+s−1. Their score gap in the direction g_A−g_N is at most C(s−1)K²/n²≤C when A≤N, and nonpositive otherwise. The prefactor sqrt(A/(A−R)) is bounded. The normalized sparse payoff relative to F is therefore at least c sqrt K. This uses the finite-product comparison and the score identity from the earlier critical proof; thresholds are far from the endpoint R=A.

Furthermore D_hit≤k log(k/A_hit)≤C K(I+log(K+2))≤C T, since A_hit≥δ and the complementary binomial term is nonpositive. Reweight the critical hit payoff by exp(−D_hit/T), losing only an absolute factor. Keep paths with no later success; their remaining probability is at least 7/8, and the path sets for different (s,R) are disjoint because the first success time and the eventual count identify the selected hit. Summing gives Ω(I K^(3/2))=Ω(T sqrt K), the minimum of the first two claimed rates in this range. The construction at T=n^(3/2) gives Ω(n^(7/4)) for all larger T by monotonicity. For bounded T no special construction is needed. This proves the sparse sharp result.

## Full moderate maximum: the same process sees all thresholds

For all budgets use the one-dimensional square-root tilt grid from the [categorical crossover](RANDOM-BUDGET-CATEGORICAL-CROSSOVER.md) on each integer shell, over actual times t≤n. Ville's inequality yields
```
P(max_{t≤n} D_t ≥ x) ≤ C (L sqrt(x+1)+x+1) exp(−x)   for x≥1.
```
No time union occurs: the fixed-vector likelihood is a martingale and Jensen controls its dual at every time. Sum shells by their exponential decay. Integrating the tail identity for exp(s max D_t) gives O(T(L sqrt U)^s) when T≤x_0 by splitting at x_0, and O(L T^(3/2)) when x_0≤T≤L². For s≤1/2 the full first-regime upper also follows by concave powering from the s=1/2 bound and T≤2. This avoids any apparent singularity as s→0.

For the lower, run the rare Bernoulli blocks in the terminal crossover **without stopping at a chosen threshold**, over the whole horizon. The same relative Poisson comparison, Gaussian grid and retained-index cutoff show for every x in [x_0,2L²] (or with any fixed enlargement of that range)
```
P(max_{t≤n} D_t ≥ x) ≥ c min(1,L sqrt(x) exp(−x)).
```
At a block crossing its actual binary D_t dominates the corresponding Poisson score, and an additive constant in the crossing level absorbs the uniform o(1) score error. No choice of the process depends on x here; this is why the tail can be integrated from below, unlike the terminal lower using one stopping level. If s≥1/2, integrate over [x_0,x_0+T] for T≤x_0, or [T,2T] for T≥x_0, giving the stated factors T and T^(3/2). For s<1/2 a single crossing at x_0 provides the lower and T≤2 costs only a constant. In general, transfer just the untruncated maximum payoff by convex vertex rounding conditional on the entire budget path.

## Full high-T comparison

The remaining, regular-budget times have critical total contribution at most C n^(3/2)L to the pathwise maximum, by summing the earlier O(sqrt(t) log(et)) fixed-time critical bounds. For nL²≤T≤n^(3/2), this is dominated by the sharp sparse n sqrt T; beyond that range the sparse critical order also dominates. For completeness a uniform upper in the unsettled region is the sparse bound plus O(min(L T^(3/2), n^(3/2)L)): on each shell restricted to regular budgets the finite tilt range is only 2 log n, and the same square-root grid then gives tail O(L sqrt(x+1) e^-x) by Ville. No matching full rate is claimed between L² and nL².

## Corollary: the two moderate anytime ranges for every fixed dimension

For d labels let r=d−1 and X_d=r log(L sqrt U). The full maximal moment is Θ_d(T (L sqrt U)^(rs)) for T≤X_d and Θ_d(L^r T^(r/2+1)) for X_d≤T≤L². The upper follows from the same Ville argument with the r-dimensional grid size O_d((L sqrt(x+1)+x+1)^r), integrating and splitting at X_d as before. For s near zero use concave powering from s=1/2 again.

For lower bounds use r independent rare-label phases. In the first r−1 phases take the terminal-policy lower at one fixed block-crossing level per phase. Those Poisson scores stay constant during the last phase. In the last phase use one unstopped Bernoulli block process and maximize only over its times, so its tail can be integrated. For T≤X_d the earlier levels are log(L sqrt U)+O_d(1); for X_d≤T≤L² they are T/r, giving a terminal factor Ω_d(L sqrt T) each. The last phase provides the binary moderate maximal factor already proved. When T lies between the binary cutoff and its r-fold multiple, the two binary formulas differ by at most a dimension-dependent constant. Horizon and phase-length logarithms differ by harmless constants, and the relative Poisson comparison tolerates any fixed upper multiple of L². Nonnegative Poisson terms of the shared baseline may be discarded, so independence of the phases suffices for the product. No claim is made for higher-dimensional high-T maxima here.

## Exact algebraic checks

The following checks the exponent cancellations and finite-budget arithmetic (344,280 and 135,000 integer instances). They do not replace the measure-change or tail arguments.

```js
let ratios=0, delta=0;
for(let a=1n;a<=30n;a++)for(let m=0n;m<=150n;m++)for(let k=1n;k<=m+1n;k++){
 // Double the total exponent in B(1-x)^k.
 let A=a+m, R=k-1n;
 if(2n*(A-R)-1n+2n*k!==2n*A+1n)throw Error("urn mass cancellation");
 ratios++;
}
for(let I=1n;I<=150n;I++)for(let n=1n;n<=300n;n++)for(let a of [1n,3n,20n]){
 // delta=2^-I/[16(1+n/a)], gross coefficient <=(2^(I+1)-2)(1+n/a).
 if((2n**(I+1n)-2n)*(a+n)>2n**(I+1n)*(a+n))throw Error("finite budget");
 delta++;
}
console.log({ratios,delta});
```
