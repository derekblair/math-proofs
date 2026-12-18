# Critical anytime adaptive binary KL grows faster than the terminal moment

Written proof, not Lean-verified or independently reviewed. No priority claim. For n adapted observations in [0,1], set D_t=t KL(S_t/t || A_t/t), where S_t is their partial sum and A_t is their accumulated predictable mean. Define
```
H_n^max = sup E exp(max_{1≤t≤n} D_t).
```
The supremum is over adapted processes, with no restriction on their filtrations. This report proves
```
c n^(7/4) ≤ H_n^max ≤ C n² .
```
In particular the maximum of the critical scores costs at least an additional factor n^(1/2) over the sharp Θ(n^(5/4)) terminal moment. This is a pathwise maximum, not the supremum of one prescribed stopping-rule payoff; the lower proof uses different evaluation times on disjoint path events. The exact maximal exponent remains open. At s<1 the maximal and terminal moment orders agree, by the [anytime report](RANDOM-BUDGET-ANYTIME-LIL.md).

The categorical case suffices by conditional vertex rounding: the max of the exponentials at fixed realized budget path is convex in all the count coordinates jointly, so the maximal exponential also satisfies conditional Jensen. We write K_t for the number of successes below.

## Lower: harvest all reached counts, not just the terminal count target

Fix large n and K=floor(sqrt(n)/8)≥2. In the first-success phase, use probabilities q_s=δ 2^s at step s while there is no success. After the first success, at each step with positive count k and previous budget a, put x=1/(Kk) and use q=a x/(1−x), until the horizon. Positive δ is sufficiently small, and ultimately tends to zero at fixed n. This makes all predictable probabilities uniformly o(1) on the finite history tree.

Let J_t=(k−1)!/a^k at a positive-count state. Conditional weights for the ratio J_(t+1)/J_t tend as δ→0 to (1−x)^k for no success and kx(1−x)^k for success; the no-success factor 1−q tends to 1. The first success at step s instead has weight q_s/A_s≥1/2, with all preceding failures tending to weight 1. After first success, each pair of limiting weights has total at least (1−1/K)(1+1/K)=1−1/K² by Bernoulli's elementary power inequality. After normalization the success probability is exactly 1/(K+1), independent of the state. With M=4K(K+1)≤n/2 ordinary steps the corresponding binomial count has mean 4K and variance ≤4K, so it reaches any target k−1≤K−1 with probability at least 1−4/(9K). Killing by factors at least 1−1/K² over at most M steps decreases this by only an absolute factor.

On a hit of the kth success at time t, the KL payoff is at least
```
exp(D_t) ≥ J_t · k^k(1−k/t)^(t−k)/(k−1)! ≥ c J_t sqrt(k)
```
by (1−k/t)^(t−k)≥exp(−k) and Stirling, with the endpoint defined by continuity. For each s≤floor(n/2) and k≤K, keep only paths whose kth hit is within M steps of the first hit s and that have no subsequent successes by n. Those events are disjoint over (s,k), since the events specify the first-success time and final count. Conditional on any successful prefix, the probability of no later success tends to 1 uniformly at fixed n. On that event the path maximum is at least the payoff at that prefix. Taking δ→0 in the finite sum, its limiting contribution for each (s,k) is at least c sqrt(k) by the normalized weights above. Sum over s,k to get c n K^(3/2)≥c' n^(7/4). No single stopping time is claimed to select all those prefixes on their mutually exclusive later events.

## Upper: charge hit times in dyadic windows

At times with A_t≥1 and t−A_t≥1, the earlier [regular tilt grid](RANDOM-BUDGET-CRITICAL-UPPER.md) bounds the contribution at each t by O(sqrt(t)(1+log t)). Summing over t≤n gives O(n^(3/2)(1+log n)). The first time t=1 contributes at most 2 in expectation. By reflection it remains to consider A_t≤1 and t≥2. When K_t=0, D_t≤2. For fixed k≥1 and 0<a≤1≤k, D(t,k,a) decreases in both a and t for t≥k. For a the derivative is −k/a+(t−k)/(t−a)≤0; for t it is log y+1−y≤0, y=(t−k)/(t−a), with continuity at t=k. So if the process has k≥1 at a sparse time, its score is at most the score at the kth success, when the budget also was at most one. We bound the maximum by the sum over kth-hit payoffs.

Fix first-success time s and consider a kth hit τ. Write
```
r=k−1,  i=s−1,  N=τ−1,  m=τ−s=N−i.
```
At a sparse hit the [binary terminal envelope](RANDOM-BUDGET-CRITICAL-UPPER.md) gives exp(D_τ)≤C sqrt(r+1) J_τ exp(g_N(r)), with g_b(r)=r+(b−r)log(1−r/b) at 0≤r≤b. At any fixed λ≥0 the process
```
1_{first success=s} J_t exp(λ (K_t−1)−(t−s)ψ(λ)),
ψ(λ)=λ−1+exp(−λ),
```
is nonnegative and supermartingale for t≥s, by the same killed-step bound as the terminal proof; at time s its expectation is at most 1 since q_s/(A_(s−1)+q_s)≤1. Apply optional sampling at the kth hit truncated to the analysis horizon. Thus for any class of hit paths admitting one fixed λ with
```
λr−mψ(λ) ≥ g_N(r)+b,
```
the contribution is at most C sqrt(r+1) exp(−b). One can separately count any finite number of such fixed tilts; no sampling at a hit selected from future events is necessary. At r=0, λ=0 gives contribution O(1) per first hit, totalling O(n).

Group N>0 into dyadic windows T/2<N≤T, with powers T of two. Bounded small windows are absorbed into constants. Recall
```
g_m(r)−g_N(r) ≥ i r²/(2T²)
```
by the first positive power-series term, including endpoints. The ideal tilt maximizing λr−mψ(λ) is −log(1−r/m), infinite when r=m. There is a grid with O(sqrt T) points working for all m≤T: round u=sqrt(1−r/m) upward to a multiple of 1/ceil(sqrt T), using the first positive point at u=0, and put λ=−2 log u'. If j=m−r and v=m(u')², the loss is v−j−j log(v/j). Here 0≤v−j≤2sqrt j+1, so it is ≤9/2 for j≥1 and ≤1 at j=0. All tilts are fixed for each window before sampling.

For early first hits i≤T/4 and small r≤T/32, m≥T/4 and the ideal tilt is at most 8r/T. Use instead a uniform grid with spacing 1/sqrt T on that interval (include zero and the last needed point). Since ψ''≤1 and m≤T its loss is at most 1/2, and its size is O(1+r/sqrt T). Hence the sum over early i contributes at most
```
C sqrt(r+1) (1+r/sqrt T) min(T,T²/r²)
```
for each r, using the geometric sum of exp(−i r²/(2T²)). Summing r≤sqrt T gives O(T^(7/4)); summing sqrt T<r≤T/32 gives O(T²), since the summand is O(T^(3/2)/sqrt r). For early i and r>T/32 use the universal grid of size O(sqrt T); the i-sum is O(1), since the exponential penalty is at least exp(−i/2048). Sum the resulting O(T) per r over at most T counts.

For late i≥T/4 and small r≤T/32, use just λ=3r/(2T). The bounds ψ(λ)≤λ²/2 and g_N(r)≤r²/[2(N−r)] show
```
λr−mψ(λ)−g_N(r)
 ≥ (r²/T) [3/2−(9/8)(N/T−1/4)−1/(2(N/T−1/32))] ≥ r²/(8T).
```
The bracket is concave for N/T∈[1/2,1] and both rational endpoint values exceed 1/8. Sum sqrt(r+1) exp(−r²/(8T)) over r for O(T^(3/4)), and over late first-time indices for O(T^(7/4)). Finally for late i and r>T/32 the universal grid and gap at least T/8192 give total O(T³ exp(−T/8192))=O(T²). Summing all windows up to the next power of two above n proves O(n²), with no asymptotic logarithmic loss in the upper bound.

## Exact scalar control

The following checks 147,085 integral late-tilt instances and 8,255 exact survival multiplier instances. They are corroborations of the algebra, not replacements for the optional-stopping and policy arguments.

```js
let gaps=0,kill=0;
for(let T=32;T<=256;T*=2)for(let N=T/2;N<=T;N++)
 for(let i=T/4;i<=N;i++)for(let r=1;r<=Math.min(T/32,N-i);r++){
  // 3/2 − (9/8)(N−i)/T − T/(2(N−r)) >= 1/8.
  let u=(11*T-9*(N-i))*(N-r)-4*T*T;
  if(u<0)throw Error("late tilt certificate");gaps++;
 }
for(let K=2;K<=128;K++)for(let k=1;k<=K;k++){
 let m=BigInt(K*k), z=BigInt(K);
 if((m-1n)**BigInt(k)*(z+1n)*z < m**BigInt(k)*(z*z-1n))
   throw Error("killed mass lower");kill++;
}
console.log({gaps,kill});
```
