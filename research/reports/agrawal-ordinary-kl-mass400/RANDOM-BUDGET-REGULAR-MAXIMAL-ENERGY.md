# The high-tilt hindsight crossover reaches n sqrt(log n)

Written proof, not Lean-verified or independently reviewed; no priority claim. The expected critical running maximum of exp(D_t), restricted to regular times with A_t,t−A_t≥1, is O(n^(3/2)(log n)^(1/4)). This improves the earlier n^(3/2) log n bound. Combined with the [sharp sparse profile](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md), it gives the unrestricted sharp orders
```
sup E exp(s max_(t≤n)D_t) ≍ n sqrt(T)   for n sqrt(log(en))≤T≤n^(3/2),
                              n^(7/4)   for T≥n^(3/2),
T=(1−s)^−1.
```
These are uniform up to absolute constants. The prior proof of this high range started at n(log(en))². No matching critical lower is asserted for the regular sector by itself, and the narrower intermediate regime around n remains open.

## A second energy for large absolute disparity

Work with categorical observations and use the [symmetric regular-sector normalization](RANDOM-BUDGET-REGULAR-CRITICAL-SHARP.md): the label that appears second at time s has shifted fraction r=(k−rho)/(t−rho), budget fraction a=A/t, and W potential. Keep rho=1/log(en). The old estimates give total mass S≤1, log S≤−c(z−z_*)² for z∈[1/2,2], and log S≤−c elsewhere. At first time s let w_s be the expected initial W weight, with w_s≤C and Σw_s≤C log(en), separately for each first-label identity. For h=r(1−r) the symmetric energy already bounds E[W exp(c s h²)] by C w_s on either strong-overrepresentation terminal event.

In addition, for either sign define ψ(r,a)=(±(a−r))_+². For b=c sqrt(s), with c a sufficiently small absolute constant, a corrected potential yields
```
E[1_first=s W_τ exp(b(ψ(r_τ,a_τ)−ψ(r_s,a_s)))] ≤ C w_s
```
at any bounded stopping time τ≥s. To see this, let d=|a−r|. The squared positive-part Taylor remainder is O(t^−2), since each coordinate changes by O(1/t). If d≤C/t this bounds the whole energy change. Otherwise |a'−r|≥d/2, where a' is the predictable next budget fraction. The exact drift identities in the preceding report imply for z∈[1/2,2]
```
d(|π−r|+|p−a|) ≤ C(|z−z_*|+1/t).
```
Indeed the respective numerators after multiplication by d/|a'−r| are bounded by constants times r(1−r) and a'(1−a'). Multiply the linear Taylor term by b, use Hoeffding on the Bernoulli(π) branch, and absorb the resulting Cb|z−z_*|/t into the negative log-mass square. The one-step log bound is C(b+b²)/t². For z outside [1/2,2] the fixed loss absorbs the deterministic perturbation O(b/t) since b≤c t. The sum of the correction from s onward is O((b+b²)/s)=O(1). After subtracting the initial energy this proves the displayed stopped estimate. The sign choice matters: a large initial deficit cannot subsidize a later excess.

## Strongly overrepresented empirical majorities

Let a favored label have count k_f at least half the current time and at least eight times its predictable budget. First suppose it was the **second** observed label. Its shifted fraction r gives r−a≥c_0 for an absolute constant, e.g. 1/4, using k_f/t≥1/2 and rho≤1/2 (the finitely small t cases may be handled by the fixed-time bound). Initially (r_s−a_s)_+≤1/(s−rho). Apply the negative-sign disparity energy, obtaining weighted mass at this terminal sector, at each deterministic t≥s, at most C exp(−c sqrt(s))w_s. The payoff ratio exp(D_t)/W_t is at most C sqrt(n) at regular times. Sum over t and s; the individual cap w_s≤C and convergence of Σ exp(−c sqrt(s)) give O(n^(3/2)).

If the favored majority label was **first**, use instead the positive energy for a−r of the second label. At the evaluated time a−r≥7/16, since the favored budget fraction is at most one eighth of its empirical fraction and shifting the second count downward increases the disparity. Split at the first second-label hit according to a_s. If a_s≤1/4 then (a_s−r_s)_+≤1/4, so the same exponential factor exp(−c sqrt(s)) and summation apply. If a_s>1/4 its initial weight is O(1/s) per s, not just O(1): the forced-prefix bound is C E[L_(s−1) p_s A_s^(rho−1)] and A_s>s/4, p_s≤1, n^rho=O(1). This event is known at time s, so apply the older symmetric energy on these initial paths. The regular terminal payoff per t is at most C sqrt(n) s^(−1/4) times their initial weight. Sum s using Σ s^(−5/4)<∞, then sum t, again O(n^(3/2)). Here and throughout, summing payoffs is an upper on the pathwise maximum, not a claim of independent time samples.

## Strongly overrepresented empirical minorities

For a favored label with count k≤t/2, use the same payoff monotonicity as in the sparse proof: with k fixed and its budget no more than k, D decreases with both budget and time. For each k charge the first bounded-search time σ_k at which its count is at least k, both labels have appeared, both budgets are ≥1 and time is at least 2k. On a path with an evaluated minority having count k, σ_k precedes that time, has the same count by monotonicity, and its budget is no larger. It is therefore eligible and still strongly overrepresented. This is a genuine stopping time, not the hindsight maximum. If no such evaluation exists it can be omitted.

At this hit, h=r(1−r)≥c k/n for either orientation including the shifted count; the payoff ratio is at most C sqrt(k). The [symmetric squared energy](RANDOM-BUDGET-REGULAR-CRITICAL-SHARP.md) is h² under strong overrepresentation, so each hit contributes at most C w_s sqrt(k) exp(−c s k²/n²) for first time s. Sum over k for O(w_s n^(3/2)s^(−3/4)). Summing s by its O(1) per-time cap up to L and total O(L) after L gives O(n^(3/2)L^(1/4)), L=log(en). This covers either order of appearances without a majority endpoint issue.

At times with no strong overrepresentation, use the earlier O(sqrt t) ratio-grid bound at that fixed time and sum t. Constant words cost O(n) by the same normalized-prefix estimate. The full regular maximal upper follows. Conditional vertex rounding of the untruncated regular-sector maximal payoff transfers it to arbitrary [0,1] observations because the set of regular times is fixed by the original budget path; the strong-order subdivisions are only used to prove the categorical upper.

## Combine with the sparse rate

The regular bound holds directly at criticality and hence at every s≤1 by monotonicity. For T≥n sqrt L the sparse profile is n sqrt T until n^(3/2) and n^(7/4) thereafter, up to constants: at the new start of the range, its T^(3/2)/sqrt(log(eT)) cap is already comparable to n sqrt T, and above it that cap is larger. Those sparse rates dominate n^(3/2)L^(1/4). The unrestricted maximum is at most the sum of the sparse and regular contributions, and the matching sparse lower remains admissible.

## Exact auxiliary control

The following checks 48,060 rational comparisons of the majority disparity after shifting the second-label empirical fraction. The stopping estimates are analytic.

```js
let C=0;
for(let n=2n;n<=180n;n++)for(let k=n/2n+1n;k<n;k++)for(let F of [2n,5n,19n]){
 let u=F*n-1n,aNum=k;  // largest allowed favored budget is k/8
 let lastMin=8n*n-aNum;
 let rNum=F*(n-k)-1n;
 if(16n*(lastMin*u-8n*n*rNum)<7n*8n*n*u) throw Error("favored first");
 let r2=F*k-1n;
 // after shifting last by rho <=1/2, r-a stays above 1/4 at all admissible t≥2.
 if(4n*(8n*n*r2-aNum*u)<8n*n*u)throw Error("favored second");
 C+=2;
}
console.log({C});
```
