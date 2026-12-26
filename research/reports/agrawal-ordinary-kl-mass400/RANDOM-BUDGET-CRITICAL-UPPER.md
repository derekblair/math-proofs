# The critical random-budget KL moment has order n^(5/4)

Written proof, not yet Lean-verified or independently reviewed. In the full adapted Bernoulli model of [the sparse lower-bound report](RANDOM-BUDGET-CRITICAL-LOWER.md), the worst-case critical moment satisfies
```
G_n(1) = Θ(n^(5/4)).
```
The new upper bound below matches the earlier lower bound. This is not a priority claim or a result about the limiting constant.

## 1. Reduction to the sparse Bellman value

Use the sparse recursion V from the lower-bound report and terminal coefficients C_k=k^k(1−k/n)^(n−k), C_0=1. For n≥2 and realized budget A≤1, exp(D)≤e² C_K/A^K: this bounds the omitted factor (1−A/n)^(-(n−K)) using log(1+y)≤y. On A=0 the observed count is zero almost surely, with the natural convention C_0/A^0=1.

At any state with current count k, budget a>0 and m draws left, V_{m,k}/a^k is a nonnegative supermartingale along the adaptive experiment. The next conditional mean q gives next budget a+q on both outcomes. Put x=q/(a+q). Conditional expectation of the next value is at most
```
a^(-k) (1−x)^k (V_{m−1,k}+x V_{m−1,k+1}) ≤ a^(-k) V_{m,k},
```
by dropping the failure probability factor 1−q. If a=0 then k=0 almost surely, and set the value to V_{m,0}; for q>0, conditional expectation is (1−q)V_{m−1,0}+V_{m−1,1}≤V_{m,0}; for q=0 it is V_{m−1,0}. Thus E[exp(D)1_{A≤1}]≤e² V_{n,0}, with arbitrary extra filtration information. Reflect for n−A≤1.

For 1≤A≤n−1, the optimum tilt at counts 1,…,n−1 is in [−2log n,2log n]; the log-likelihood exponent has second derivative in [−n/4,0]. A grid of that interval with mesh ≤1/sqrt n approximates the optimum within 1/8. Use the actual included endpoint tilt ±2log n for k=0,n, losing at most n² exp(−2log n)=1. Each grid exponent has expected exponential at most 1 by the predictable exponential martingale and Jensen. Summing therefore gives central contribution O(sqrt n log n). We have proved G_n(1)≤2e² V_{n,0}+O(sqrt n log n), while G_n(1)≥V_{n,0} by the sparse construction.

## 2. A Chernoff envelope for the sparse killed chain

Normalize W_{m,k}=V_{m,k}/(k−1)! for k≥1. The stay and increment weights are (1−x)^k and kx(1−x)^k, which sum to at most 1. Model the missing weight as killing. For λ≥0 and z=kx the tilted mass multiplier in any step is at most
```
(1−x)^k(1+kx exp(λ)) ≤ exp(−z)(1+z exp(λ))
 ≤ exp(ψ(λ)),     ψ(λ)=λ−1+exp(−λ).
```
The last inequality optimizes in z≥0 at 1−exp(−λ). Start at k=1 with m steps, and write r=k−1 for terminal increments while alive. Thus the expected alive value of exp(λr−mψ(λ)) is at most 1 for every fixed λ. The positive-tail Chernoff bound at count r≤m is exp(−g_m(r)), where g_b(r)=r+(b−r)log(1−r/b), obtained by λ=−log(1−r/m), with a limit at r=m.

Set N=n−1. Stirling and the exact identity g_n(k)−g_N(k−1)=1+(n−k)log(N/n)≤1 bound W_{0,k} by f(r)=C sqrt(r+1) exp(g_N(r)). Also, for r≤m≤N,
```
g_m(r)−g_N(r) ≥ (N−m)r²/(2N²),
```
by expanding g_b(r)=∑_{j≥2}r^j/(j(j−1)b^(j−1)), continuous at the endpoints. All constants below are absolute.

## 3. Paying once per square-root group, not once per count

When m≤N/2 the Chernoff bound and summation by parts give the alive expectation of f(r) at most
```
f(0)+∑_{r=1}^m (f(r)−f(r−1)) exp(−g_m(r))
 ≤ C′[1+∑_{r≥1}(r^(-1/2)+r^(3/2)/N) exp(−r²/(4N))]
 = O(N^(1/4)).
```
Here log f has derivative at most 1/(2r)+2r/N when comparing r to r−1 for r≤N/2, using 1/(2(r−1+1))=1/(2r) and g_N′(r)=−log(1−r/N)≤2r/N. The final sum follows by rescaling r by sqrt N. The case m=0 is immediate.

When m>N/2, put i=N−m. Let j=m−r be the remaining gap to the largest possible count. Group j by ceil(sqrt j). For each group pay for one tilt with v=min(m,ceil(sqrt j)^2), and use v=1 for j=0; the corresponding λ=log(m/v) is nonnegative. The supremum g_m(r) is obtained at v=j in
```
λr−mψ(λ)=m−v+j log(v/m).
```
The loss from rounding is v−j−j log(v/j)≤(v−j)^2/(2j)≤9/2 for j≥1 (use v−j≤2sqrt(j)+1). At j=0 the loss is 1. It follows from the fixed-tilt bound that each group's contribution to the alive expectation of f is at most an absolute constant times
```
max over the group of sqrt(r+1) exp(−i r²/(2N²)).
```
No independence of the controls is required, because the exponential-moment multiplier bound holds conditionally at every step.

For r>m/2>N/4, all such group contributions sum to O(N exp(−i/32)): there are O(sqrt N) groups and each contributes O(sqrt N exp(−i/32)). For r≤m/2, the full groups have integer width at least c sqrt N, since j≥m/2>N/4 and consecutive square boundaries differ by 2ceil(sqrt j)−1. There are at most two clipped end groups. Thus an interval of r-length T≥sqrt N intersects O(T/sqrt N+1) of these groups.

Take T=N/sqrt(i+1), which is at least sqrt N when m>N/2. If i=0, sum once over the single interval [0,N]. If i≥1, split r into half-open intervals [lT,(l+1)T), l=0,1,…, clipping to r≤m/2. Inside each such interval the upper envelope is O(sqrt((l+1)T) exp(−l²/4)); a group crossing an interval boundary can be charged on each side, which only increases the bound. Summing the convergent Gaussian-weighted series bounds this contribution by
```
O(T^(3/2)/sqrt N) = O(N/(i+1)^(3/4)).
```
All these are upper bounds for any policy, so also for W_{m,1}. Sum over m since V_{n,0}=1+∑_{m=0}^N W_{m,1}. The first half contributes O(N^(5/4)); the near half contributes O(N∑_{i≤N/2}(i+1)^(-3/4))+O(N)=O(N^(5/4)). Together with the reduction and the earlier lower bound this proves the stated order.

Controls: 70,886 integer pairs (m,j) at selected m through 65,536 passed the exact grid displacement inequality (v−j)²≤9j for j≥1 and the endpoint convention. A separate 7,688-case diagnostic checked the centered finite-tilt grid; neither diagnostic replaces the analytic argument. The earlier O(n^(3/2)) route charged each count individually; the square-root grid eliminates that loss.
