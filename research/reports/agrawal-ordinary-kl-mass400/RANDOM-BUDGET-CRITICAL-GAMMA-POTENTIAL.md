# Exact critical anytime binary KL rate via a gamma potential

Written proof, not Lean-verified or independently reviewed. No priority claim. The [earlier maximal binary lower bound](RANDOM-BUDGET-CRITICAL-MAXIMUM.md) is sharp:
```
sup E exp(max_{1≤t≤n} D_t) = Θ(n^(7/4))
```
over arbitrary adapted [0,1]-valued observations with the realized predictable reference. The corresponding terminal supremum is Θ(n^(5/4)). The new argument also sharpens the [near-vertex critical categorical bound](RANDOM-BUDGET-CATEGORICAL-CRITICAL-SPARSE.md): with r small budgets and one baseline, the sector upper is O_r(n^(5r/4)) for r=1,2,3, O(n^5(1+log n)) for r=4, and O_r(n^((3r−2)/2)) for r≥5. Thus this sector has the matching power with no logarithmic loss for up to four total labels. The unrestricted categorical critical upper for d≥3 is not resolved by this sector improvement.

## A nearly supermartingale gamma potential

The sparse killed recursion after a first rare appearance has ordinary transitions with weights P for staying and P z for one old-count increment, where z=Σ k_i x_i, P=∏(1−x_i)^k_i, and K=Σ k_i>0. Actual regular stay probabilities only reduce the stay weight. Weighted AM–GM with weights k_i/K gives P≤(1−z/K)^K. Let r count the ordinary increments after the first appearance and assume that K=r+v with 1≤v≤h and h fixed. The label-specific first appearances after the first are not ordinary increments.

For a real A≥r+1/2 define
```
F(A,r) = sqrt(A) exp(A) Γ(A−r) / A^(A−r).
```
Use A=a+m at ordinary step count m and take a≥1/2. Let B=F(A+1,r+1)/F(A,r) and y=F(A+1,r)/F(A+1,r+1). The gamma functional equation gives
```
B=e (A/(A+1))^(A−r−1/2),   y=(A−r)/(A+1).
```
The ordinary one-step conditional weighted potential ratio is bounded by B(1−z/K)^K(y+z). For 0≤z≤K, direct differentiation, with the endpoint limits, gives maximum
```
B (1−(1−y)/(K+1))^(K+1).
```
Write s=r+1 and η=1/(A+1), so 1−y=sη and A−r−1/2=1/η−s−1/2≥0. Apply log(1−u)≤−u−u²/2 to both logarithms in this maximum. The constant and linear terms cancel exactly and leave an upper bound on the log ratio:
```
(η²/2)(s+1/2−s²/(K+1)) ≤ (η²/2)(h+1/2).
```
Indeed s−s²/(K+1)≤K+1−s≤h. This estimate uses the exact power (1−z/K)^K, not its weaker exponential bound; discarding the power loses the cancellation. The ratio can slightly exceed 1, but the displayed excess is summable over ordinary steps. Multiplying the path potential by exp(−(h+1/2)Σ_(j<m)(a+j+1)^(-2)/2) makes it an ordinary-step supermartingale. The correction remains within two positive constants depending only on h. At a prescribed first appearance of a new label the normalized weight is at most 1, and A and r do not change.

For all A−r≥1/2, two-sided Stirling bounds (or Stirling for A−r≥1 and continuity on [1/2,1]) give
```
F(A,r) ≍ sqrt(A/(A−r)) exp(g_A(r)),
g_b(r)=r+(b−r)log(1−r/b).
```
In particular F(a,0) is bounded by an absolute constant. For the comparison at a target with N=m+i≥r, where i is the count of steps before the first appearance, choose a=i/2 if i≥1. Then A≤N and
```
F(A,r) ≥ c exp(g_N(r)+ i r²/(4N²))
```
by the first quadratic term in the positive power series for g_A−g_N. At i=0 choose a=1/2. Now A=N+1/2, and for N>0
```
g_N(r)−g_(N+1/2)(r) ≤ (1/2) log((N+1/2)/(N+1/2−r)) + 1/2.
```
To see this, integrate log(u/(u−r))−r/u from N to N+1/2. Bound u above by N+1/2 and write j=N−r. The extra integral is at most ∫_0^(1/2) log((j+1/2)/(j+x)) dx≤∫_0^(1/2) log((1/2)/x) dx=1/2. The argument is also valid at the improper endpoint r=N, by continuity. The square-root prefactor in F exactly compensates this boundary term; N=r=0 is immediate. Consequently the same comparison with penalty i r²/(4N²) (zero when i=0) holds for all first times.

## Apply to the binary pathwise maximum

As in the earlier maximal report, each sparse-budget score at a positive count is at most the score at its most recent success. The all-zero sparse path is uniformly bounded; the regular sectors together cost O(n^(3/2)(1+log n)) and the first draw contributes a constant. Reflect to treat the other small-budget side.

Fix first hit s and kth hit τ, and put i=s−1, r=k−1, m=τ−s, N=τ−1. The raw factorial potential J_t=(k_t−1)!/A_t^k_t, on the event of that first hit, has expectation at most one at s. The gamma-corrected product with J is a nonnegative supermartingale thereafter by the ordinary-step argument, with h=1. Apply optional sampling at the kth hit truncated to n. On paths that hit k at a sparse budget, the payoff is at most C sqrt(r+1) J_τ exp(g_N(r)) by the earlier terminal envelope. Using N≤n and the comparison for F, the expected contribution of these paths is at most
```
C sqrt(r+1) exp(−i r²/(4n²)).
```
This uses no time union or hindsight choice in optional sampling: the kth hit is itself a stopping time, and the bound applies to any subset of its paths. The pathwise maximum was upper-bounded by summing over the individual hit payoffs.

Sum over first times i and counts r. The r=0 term costs O(n). For r≥1, the i-sum of the exponential is O(min(n,n²/r²)). At r≤sqrt n sum n sqrt(r+1), giving O(n^(7/4)); at r>sqrt n sum O(n² r^(-3/2)), also O(n^(7/4)). The interval-valued case follows by conditional Jensen for the pathwise maximum as before. Together with the prior disjoint-prefix lower bound this yields the claimed exact order.

## Apply to categorical near-vertex terminal scores

Fix a schedule of h first appearances, earliest at s=i+1, and put N=n−h. There are precisely m=N−i ordinary steps after the first appearance, excluding the h−1 more prescribed appearances. At ordinary steps the positive rare count total is r+v with 1≤v≤h, so the same F bound works; at prescribed appearances keep A and r unchanged and multiply by normalized mass at most 1. Before the first appearance the ordinary stay bound is one. Thus the expected normalized terminal gamma potential restricted to this schedule is O_h(1).

The earlier near-vertex estimate bounds the normalized terminal payoff by C_h(r+1)^(h/2) exp(g_N(r)). Applying the comparison for F yields an expected payoff bounded for each schedule by
```
C_h sup_(0≤r≤N) (r+1)^(h/2) exp(−i r²/(4N²))
≤ C'_h (N/sqrt(i+1))^(h/2)
```
for N≥1, with a constant handling N=0 or bounded n. The last inequality follows by scaling r by N/sqrt(i+1), using r≤N when i=0. For each i there are O_h(n^(h−1)) schedules with the other times and identities specified (constants may also depend on the total fixed number of labels). Sum (i+1)^(-h/4) over i and add the all-baseline term; this gives the powers stated above. Sector transfer to arbitrary adapted simplex observations is by conditional rounding, and the existing sparse-phase lower applies within this budget sector. No gain is claimed for mixed budgets.

## Exact scalar control

This checked 150,300 comparisons for the rational coefficient controlling the uniform cancellation. The proof of the log inequality and the stochastic processes is analytic, not inferred from the check.

```js
let cancel=0;
for(let h=1;h<=24;h++)for(let r=0;r<=500;r++)for(let k=r+1;k<=r+h;k++){
 const s=r+1;
 // 2*(s+1/2-s^2/(k+1)) <= 2*h+1
 if((2*s+1)*(k+1)-2*s*s>(2*h+1)*(k+1))throw Error("uniform cancellation");
 cancel++;
}
console.log({cancel});
```
