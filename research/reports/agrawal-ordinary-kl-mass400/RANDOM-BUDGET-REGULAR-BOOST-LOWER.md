# Adaptivity increases critical binary KL moments at polynomially large budgets

Written proof, not Lean-verified or independently reviewed; no priority claim. Fix 0≤α<β<1 and β<σ<1. For n adapted Bernoulli observations with realized cumulative mean A_n and score D_n, one policy (depending on n and the tilt) has
```
E[exp(sD_n) 1_{n^α≤A_n≤n^β}]
 ≥ c_(α,β,σ) min(sqrt(T log n), sqrt(n) (log n)^(3/4))
```
uniformly for T=(1−s)^−1≥n^σ, including the critical s=1. In particular the critical restricted moment is Ω(sqrt n log^(3/4)n), while any iid fixed-rate Bernoulli critical moment is Θ(sqrt n). This gain does not use budgets below one or on a fixed positive fraction of n. The known upper on all regular budgets is O(sqrt n log n); this report does not close the remaining logarithm.

The construction uses long early runs of the common outcome, briefly raises the rare count under a normalized change of weights, then lets an elementary urn law amplify it. All steps are genuine finite probabilities, with no sparse zero-budget limit in the conclusion.

## The exact two-count normalization

Write k,l=t−k for positive counts and A,B=t−A for their budgets. Use
```
W_t = exp(t) sqrt(t) (k−1)! (l−1)! / (A^k B^l).
```
A step with rare probability p updates A,B by p,1−p. Set x=p/(A+p), y=(1−p)/(B+1−p), P=(1−x)^k(1−y)^l, and z_1=kx, z_0=ly. The weighted rare and common factors for the ratios W_(t+1)/W_t, including their actual transition probabilities, are
```
e sqrt((t+1)/t) P z_1   and   e sqrt((t+1)/t) P z_0 .
```
At a normalized transition the rare probability is therefore z_1/(z_0+z_1), and the total factor is the common prefactor times z_0+z_1. These are identities; they define a different weighting, not the law of the original observations.

If the policy chooses p=A/t, then x=y=1/(t+1). The total weight is e(t/(t+1))^(t+1/2), and the normalized rare probability is k/t. The totals have product bounded below by an absolute constant over any time interval: their log is between −1/(4t(t+1)) and zero by the [elementary telescoping log bounds](RANDOM-BUDGET-CRITICAL-ELEMENTARY-POTENTIAL.md). Starting with positive counts k,l, the normalized law is the usual Pólya urn with a Beta(k,l) Bernoulli-rate mixture. The actual probability p is constant during this stage, and the budget fraction is preserved exactly.

On every positive-count path the payoff satisfies
```
exp(D_t)/W_t ≍ sqrt(kl/t).
```
This is immediate after canceling the budget powers and using the same elementary factorial comparison. For iid Bernoulli data the unweighted critical moment is independent of its fixed rate p∈(0,1), by direct cancellation with the binomial probability, and is Θ(sqrt n) by summing the usual normalized binomial masses. The order follows from an interior count interval for the lower and the bound C sqrt(n/((k+1)(n−k+1))) including endpoints for the upper.

## Introductions at geometrically spaced budgets

At an admissible first rare hit s, choose its current cumulative budget A_s on a geometric ladder. Set I=floor(c_0 log n) with c_0=(β−α)/(4 log 2). In the high-T construction the ladder starts at step one; in the delayed version below it starts after s_0 deterministic common steps. At its jth candidate, given no previous hit, use rare probability δ 2^j, where δ=16(s_0+I)n^(α−1). There are I candidates; no first hit by its end can just continue deterministically common. We count only j in the last half of the ladder. The cumulative prefix rare budget is at most 2δ 2^I=o(1) in either version. Moreover p_s/A_s≥1/2 at each candidate hit. The probability of the no-rare prefix before s is at least 1−A_s, since its probabilities on that path are deterministic. With counts (1,s−1) at s,
```
E[W_s 1_first hit at s]
 = [exp(s) sqrt(s) (s−2)!/(s−A_s)^(s−1)] · (p_s/A_s) · P(no prior hit)
 ≥ c.
```
The first bracket has a constant lower bound from the factorial comparison, since replacing s−A_s by s only decreases it. We only use s≥2. All subsequent allowed policies have A_n≥n^α and A_n≤n^β as verified below, so their entire selected contribution lies in the regular budget band.

## High T: a normalized count boost before the urn phase

For T≥n, take s_0=0 and θ=γ min(I^(-1/2), T/(n log n)), with a fixed sufficiently small γ>0. At s in the counted interval, s≈I≈log n and sθ is bounded below by a positive constant depending on α,β. Run the following warm-up from t=s to 2s: with current rare count k, choose p=A x/(1−x) for x=θ/k. Thus z_1=θ exactly. On every trajectory A grows by a factor at most exp(C sθ)≤exp(C sqrt(log n)). Because A_s≤C(log n)n^(α−1+c_0 log 2), all warm-up budgets and probabilities remain o(1) at polynomial rate.

Restrict during the warm-up to k≤C_* sθ, for a large fixed constant C_* (enlarge it to cover the initial 1). Then the common count l≈s and z_0=(t−k)(1−p)/(t−A+1−p)=1+O(θ). With z=z_0+z_1=1+O(θ), we have
```
log P ≥ −z−C(z_1²/k+z_0²/l) ≥ −z−C(θ²+1/s).
```
This follows from log(1−u)≥−u−C u² for 0≤u≤1/2 and the uniform bounds x≤θ, y=O(1/s). Hence the log total ordinary weight, 1+log z+log P+log((t+1)/t)/2, is at least −C(θ²+1/s). Its product over s steps is bounded below, since sθ²=O(1).

After dividing by those totals, the rare step probabilities while below the cap are between cθ and Cθ. Coupling to independent uniforms, binomial lower and upper tails show with uniformly positive probability that k at time 2s is Θ(sθ) and the cap has not been exceeded. For large sθ use Chebyshev with the two constant-factor binomial means; for bounded sθ the seed count 1 already gives the lower and a sufficiently large cap makes the upper hold by Markov. Since counts never decrease, an upper comparison at the end also prevents an earlier cap exit. These good paths retain constant total weighted mass relative to the first-hit weight.

Now switch to p=A_(2s)/(2s) for the rest of the horizon. Under the exact normalized urn law with k_0≈sθ initially, its mixture rate P has mean μ=k_0/(2s)≈θ and second moment at most 2μ². Hence P is between μ/2 and 16μ with probability bounded below, by Paley–Zygmund and Markov. The final rare count is then Θ(nθ), with common count Θ(n), by binomial concentration (θ≥c/log n). The weight retained during the urn is bounded below by the telescoping factor. Its terminal payoff relative to W_n is at least c sqrt(nθ).

All selected paths satisfy n^α≤A_n≤n^β: the first hit already has A_s≥16I n^(α−1), the urn scales A_(2s) by n/(2s), and the upper growth bound from the geometric phase and warm-up is n^(α+c_0 log 2+o(1))<n^β. Write D_n≤k log(k/A_n) since k≫A_n in this band for large n. On the selected urn paths D_n≤C n θ log n≤C T, so replacing exp(D_n) by exp(sD_n) loses a constant. Sum the disjoint first-hit times to obtain
```
Ω(I sqrt(nθ)) = Ω(min(sqrt(T log n),sqrt(n) (log n)^(3/4))).
```

## Delayed introductions for n^σ≤T≤n

Set s_0=ceil(n log n/T), run the same I-step geometric ladder after s_0 deterministic common outcomes, and switch directly at first hit to p=A_s/s, without a warm-up. Now s≈n log n/T, and δ2^I=o(1) since σ>β>α+c_0 log 2. The actual terminal A_n=n A_s/s still lies between the asserted powers. The normalized urn starts with (1,s−1), and its Beta mixture, by the same moments, gives k_n=Θ(n/s)=Θ(T/log n) on a positive-weight event. This exceeds n^β asymptotically, and D_n≤C T holds. Each first time contributes Ω(sqrt(T/log n)); summing I≈log n yields Ω(sqrt(T log n)). This completes the claimed lower and explicitly keeps every successful leaf within the stated budget band.

## Exact normalization control

The following checks 23,980 exact branch identities for the constant-rate urn stage using the factorial budget ratios themselves. The warm-up concentration and asymptotics are analytic.

```js
let checked=0;
const Q=(a,b=1n)=>[a,b], M=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c], P=([a,b],k)=>[a**k,b**k];
const E=([a,b],[c,d])=>a*d===b*c;
function f(k){let z=1n;for(let j=2n;j<=k;j++)z*=j;return z}
for(let t=2n;t<=30n;t++)for(let k=1n;k<t;k++)
 for(let b=1n;b<4n*t;b+=3n){
  const l=t-k,a=4n*t-b, A=Q(b,4n), B=Q(a,4n);
  const A1=M(A,Q(t+1n,t)), B1=M(B,Q(t+1n,t));
  const J=(K,L,U,V)=>div(Q(f(K-1n)*f(L-1n)),M(P(U,K),P(V,L)));
  const J0=J(k,l,A,B), common=P(Q(t,t+1n),t);
  if(!E(M(Q(b,4n*t),div(J(k+1n,l,A1,B1),J0)),M(common,Q(k,t+1n))))throw Error("rare");
  if(!E(M(Q(a,4n*t),div(J(k,l+1n,A1,B1),J0)),M(common,Q(l,t+1n))))throw Error("common");
  checked+=2;
 }
console.log({checked});
```
