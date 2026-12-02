# Uniform crossover bounds for adaptive categorical KL

Written proof, not Lean-verified or independently reviewed; no priority claim. For d≥2 fixed, put r=d−1, L=log(en), U=log(eL), X_d=r log(L sqrt U), and T=(1−s)^−1 for 0≤s<1. Let G_(n,d)(s) be the worst terminal moment of exp(sD) for adapted simplex observations with the realized cumulative predictable reference. The following regimes are sharp uniformly in s (constants can depend on d):
```
G_(n,d)(s) ≍_d
  (L sqrt U)^(r s)   for 1≤T≤X_d,
  L^r T^(r/2)        for X_d≤T≤L²,
  T^r                for L²≤T≤n,
  (n T)^(r/2)        for n L²≤T≤n^(3/2).
```
In n≤T≤nL² the upper is O_d((nT)^(r/2)(1+L sqrt(n/T))) and lower is Ω_d((nT)^(r/2)); the gap is not claimed closed. In the near-vertex sector (all r nonbaseline budgets at most one), the entire interval L²≤T≤n^(3/2) has the matching two sparse rates T^r and (nT)^(r/2), without that gap. No new full-class critical claim. For d=2 the [binary result](RANDOM-BUDGET-CRITICAL-CROSSOVER.md) already settles all ranges.

## Square-root tilt grid for all budget sizes

First work with categorical observations, then transfer the untruncated exp(sD) by conditional vertex rounding. The categorical shell argument gives, at any cutoff x≥0 on D≤x, a maximal-count pivot and finite relative ideal tilts λ_i bounded in magnitude by x+1+log n. It gives k_i min(λ_i²,|λ_i|)≤C_d x for every positive nonpivot count and square loss k_i δ_i²/2 when rounding downward. Choose signed geometric spacing ratio 1+1/sqrt(x+1) for magnitudes n^(-1/2) through 1, and equally spaced sqrt(|λ_i|) with mesh 1/sqrt(x+1) above 1, as in the binary improvement. Downward error in the small band is at most n^(-1/2); in the large band it is at most 3 sqrt(|λ_i|)/sqrt(x+1). For zeros choose tilt −(x+2+log n) with bounded loss, since the pivot ratio is at most exp(x+1). Include endpoints and zero. This one predetermined family for all scores D≤x has size
```
O_d([L sqrt(x+1)+x+1]^r).
```
Each fixed likelihood vector controls its exponential dual in expectation by one. Therefore this is also an upper bound for M_d(x)=E[e^D 1_{D≤x}]. Integrating against T^(-1) exp(−x/T) gives O_d((L sqrt T+T)^r). For T≤X_d split the integral at X_d and use M_d(x)≤e^x below the cutoff, giving O_d((L sqrt U)^(rs)) for s≥1/2; Jensen from s=1/2 gives it also for smaller s. The integral above the cutoff is bounded by a constant times exp(−X_d/T)[L sqrt(X_d+T+1)+X_d+T+1]^r, using moments of an exponential variable. This gives the first three uppers.

For lower bounds use r independent common-baseline phases of lengths floor(n/r). At moderate thresholds use the [relative Poisson coupling and OU lower](RANDOM-BUDGET-CRITICAL-CROSSOVER.md) in each phase, scoring only its rare-label Poisson term. If T≤X_d require each phase cross at x≈log(L sqrt U) (probability bounded from below); if T≥X_d require level x=T/r. Add all phase scores and multiply independent probabilities. This gives the first and second lower bounds, since exp(−s·o(1)) is bounded below uniformly and T/r at the upper end is at most order L². Changing L and U to match floor(n/r) only shifts the lower control threshold by O_d(1); the relative Poisson estimates hold unchanged with a fixed constant times L² as upper cutoff. The [explicit sparse finite policies](RANDOM-BUDGET-CRITICAL-WINDOW.md) also apply with the Poisson score (the lower transport uses the normalized coefficient k^k exp(−k)); upper control of the attained Poisson score by k log(k/A)+1 has the same order. Their product gives Ω_d(min(T,sqrt(nT),n^(5/4))^r), proving the remaining stated lowers in the sparse sector as well.

## A budget charging lemma for successive introductions

For a fixed rare label before it appears, its accumulated budget a is nondecreasing and its next increment q is known from the past. Let a'=a+q. The old/stay transitions in the normalized potential below have conditional total mass at most one. An allowable new-label jump has normalized weight at most a constant times a nonnegative cost f(a,a')≤1 with f(a,a')≤V(a')−V(a), where V is nondecreasing, 0≤V≤C. Summing all possible first-jump times costs at most min(n,C) times that constant, not n separately for each interval of a. Indeed, the ordinary continuation weighted by C−V(a) plus the accumulated first-jump mass is a supermartingale within the stage: a' is predictable and the mass of ordinary transitions is at most one. For the bound n use the same argument with the number of remaining steps. Apply the bound successively in a fixed order of first introductions, conditioning at the previous jump; any later-stage bound can be applied from any start state and remaining length. Wrong new labels and histories not satisfying the prescribed order or branch are killed. This proof allows arbitrary extra filtration signals. It needs no independence of the different budget paths.

For a rare terminal count in a dyadic block K≤k<2K with A≤1 and D≤x, we have A≥a_0=exp(−x/K−1) and feasibility x≥K(log K−1) for large K, since g(k,A)≤D. Write rho=min(1/2,1/log(2K+2)). Choose whether its first-introduction budget was below a_0, and partition over these finitely many patterns.
- If early, use shifted factorial normalization with offset rho and absorb a_0^(-rho) into its introduction weight. The new jump costs a_0^(-rho) q(a')^(rho−1) for a'≤a_0. This is ≤1 and bounded by the increment of V(a)=(min(a,a_0)/a_0)^rho/rho by integration.
- If late, use offset zero. Its jump costs q/a' for a_0≤a'≤1. It is ≤1 and bounded by the increment of V(a)=1_{a≥a_0}+log(max(a_0,min(a,1))/a_0): the first crossing costs at most one, and subsequent increments are covered by the logarithmic integral.

Thus the per-label charge is at most C min(n,(x+1)/K), because the possible log(2K+2) from 1/rho is absorbed by feasibility. The normalized terminal factors cost O(sqrt K) per count block: the shifted factorial contributes K^rho=O(1) and the terminal A^(-rho) was bounded by a_0^(-rho) and charged at introduction. Labels with k=0 have no tracked arrival. Their factors exp(A) are bounded on the sector and counted together with the other rare exp(A) factors.

## Apply the charging lemma to near-vertex and mixed outcomes

For the near-vertex case, freeze the corrected gamma potential clock before the first introduction and on each introduction; start it at A=1/2,R=0, where it is an absolute bounded value. On an ordinary step use the shifted positive count total
```
K' = Σ_(already present i) (k_i−rho_i)
   = R+v−Σ_i rho_i,
```
where R counts old-label increments and v labels have entered. Weighted AM–GM gives the bound (1−z/K')^K' on the product of denominator-update weights, with z=Σ (k_i−rho_i)u_i. The scalar cancellation proof is valid for this real K': when v≥1, K'+1≥R+1 and K'+1−(R+1)≤v. Thus the same exp(C_d/A) correction makes the ordinary mass at most one. At a new introduction the gamma factors are unchanged. The rare terminal envelope contains exp(g_N(R)), N=n−v; the gamma horizon A at terminal is ordinary steps since the first appearance plus 1/2, which is ≤N except the known half shift when the first appearance is at time one. The [elementary gamma comparison](RANDOM-BUDGET-CRITICAL-ELEMENTARY-POTENTIAL.md) dominates exp(g_N(R)) in either case. Uniform Stirling-free shifted factorial estimates follow from the same finite product with residue 1−rho∈[1/2,1]. Consequently the total truncated mass for each vector of dyadic count blocks is at most C_d times the product of sqrt(K_i) min(n,(x+1)/K_i). There are only a fixed number of label orders and early/late patterns.

For a genuinely mixed sector with r' rare and c≥2 regular labels, use the same shifted raw factorial normalization with the regular Poisson likelihood. Its ordinary mass remains at most one since exp(1−q−S) B(S+z)≤1 with z computed using shifted counts. A new arrival costs at most e times the rectangle charge above. No gamma clock is needed in this sector because the Poisson decomposition has no terminal exp(g_N) term. The optimized regular Poisson grid has O_d(n^(c/2) L^(c−1)) points, using the largest-budget pivot and the negative-tilt square-root grid from the earlier mixed proof. This is valid independently of the cutoff.

Summing all dyadic products gives a per-rare-label factor
```
Σ_(dyadic K≥1) sqrt(K) min(n,(x+1)/K)
  = O(min(x+1,sqrt(n(x+1)))) .
```
The constants are uniform at x=0 by adding the zero-count cases. Thus the near-vertex truncated mass has the rth power of this bound; the mixed truncated mass has its r'th power times the regular grid size. Integrate via moments of the exponential variable as above. For T≥n the near-vertex upper is O((nT)^(r/2)). The ratio of the mixed upper to (nT)^((d−1)/2) is O_d(sqrt n L^(c−1)/T^((c−1)/2)). This is bounded for c≥3, and for c=2 it is O(L sqrt(n/T)). The all-regular fixed critical estimate O_d((sqrt n L)^(d−1)) is also smaller. Combine with the independent-phase lower to obtain the high-T range and the stated gap.

## Exact stage sanity check

The following small finite branching test uses integer masses and budgets to independently check the product of rectangle caps. It is not a test of the asymptotic proofs or the stochastic lower comparisons.

```js
let tested=0,seed=73;
function U(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k}
for(let it=0;it<1600;it++){
 let n=3+U(6), h=1+U(3), C=Array.from({length:h},()=>1+U(6));
 let p=Array(h).fill(0);
 function walk(t,j,b){
  if(j===h)return 8n**BigInt(n-t);
  if(t===n)return 0n;
  let b0=b[j], cap=C[j], b1=b0+U(1+cap-b0), inc=b1-b0;
  let w=U(9), jump=U(1+Math.min(8,inc));
  let a=b.slice();a[j]=b1;
  let mass=BigInt(w)*walk(t+1,j,a)+BigInt(8-w)*walk(t+1,j,a);
  if(jump)mass+=BigInt(jump)*walk(t+1,j+1,a);
  return mass;
 }
 let result=walk(0,0,p);
 let cap=C.reduce((a,b)=>a*BigInt(Math.min(8*n,b)),1n);
 if(result*8n**BigInt(h)>cap*8n**BigInt(n))throw Error("discrete stage bound");
 tested++;
}
console.log({tested});
```
