# Sharp logarithmic effects in critical categorical KL

Written proofs, not Lean-verified or independently reviewed; no priority claim. Fix h rare labels and one baseline, and restrict to the sector where every rare realized budget is at most one. At terminal time consider E[exp(D_n) 1_sector]; for the anytime version consider E[max(1,max_{t≤n, sector at t} exp(D_t))]. Take suprema over adapted observations in the (h+1)-simplex. Then:
- The terminal order is Θ(n^(5h/4)) for h≤3 and **Θ(n^5 log n) for h=4**.
- The anytime order is Θ(n^(7/4)) for h=1 and **Θ(n^3 log n) for h=2**.
- For h≥5 terminal, the exact polynomial exponent is (3h−2)/2, between that power divided by O_h((1+log n)^(h/2−2)) and that power. For h≥3 anytime, the exact exponent is 3h/2, up to a factor O_h((1+log n)^(h/2−1)).

These are sector results, not sharp unrestricted categorical moments. The case h=2 gives a full-model lower bound on the critical running maximum with three outcomes. A separate fact below separates bounded stopping from hindsight in the binary case.

## Anytime upper on the near-vertex sector

Use the normalized gamma potential from [the preceding report](RANDOM-BUDGET-CRITICAL-GAMMA-POTENTIAL.md), including its bounded correction and initial-time exponential penalty. Write K for the total rare count. At a sparse time t≥2h, the payoff is at most exp(2h) times the surrogate
```
U_t = (1−K/t)^(t−K) ∏_{i:k_i>0}(k_i/A_i)^k_i.
```
While K is unchanged this surrogate is nonincreasing: each A_i increases and the baseline factor decreases with t, by differentiation and the endpoint convention. Thus the maximum for positive K is bounded by the sum of the surrogate payoffs at individual total rare hit times, irrespective of whether the exact KL score decreases between hits. The K=0 term is bounded. Times t<2h only cost a constant depending on h, by the finite alphabet bound in the preceding reports.

For a fixed first-appearance schedule with v≤h appeared labels at the selected hit, earliest at i+1, let R=K−v count old-label increments. The same normalized corrected gamma potential can be stopped at the kth total hit, killing branches whose appearances violate the fixed schedule. At the required new arrivals the normalized factor is at most 1 and the gamma clock does not move. On the surviving selected paths, the expected surrogate contribution is at most C_h(R+1)^(v/2) exp(−i R²/(4n²)); this is the terminal potential comparison with the actual stopped N=t−v, then N≤n. After summing i, the factor is C min(n,n²/R²) for R≥1 and n for R=0. There are O_h(n^(v−1)) choices of subsequent prescribed times and identities for each i. Summing R≤sqrt n gives O_h(n^(5v/4+1/2)); above sqrt n the summand before the schedule factor is O_h(n² R^(v/2−2)). This yields O(n^(7/4)) at v=1, O(n³ log n) at v=2 and O_h(n^(3v/2)) at v≥3. Sum the finitely many v. Coupled vertex rounding extends this to simplex observations by convexity of the maximum of the individual time payoffs with the realized budget indicators held fixed.

## A sparse urn policy that attains the large-count contributions

It suffices to use the h designated categorical labels and baseline 0. Fix a large n and a single adaptive policy as follows. Prospective new-label probabilities are δ 2^t at step t, for the next unobserved label in order, until that label first appears. All other unobserved rare labels have zero probability. After the first appearance at time i+1, set a=ceil(sqrt(i+1)). For the lower estimate only keep i in [(L_h log n)^2,n/(100h)], with a sufficiently large constant L_h. On other first times define any continuation, e.g. deterministic baseline. The policy depends on the observed first time, not a chosen target horizon or subsequent arrival schedule.

After the first arrival, let m count ordinary steps only, excluding the subsequent first arrivals, and R count old-label successes. At every step give only the most recently introduced old label (current count j≥1, current budget b>0) nonzero old rare probability q=b x/(1−x), where
```
A=m+a,   z=(R+1)/(A+1),   x=z/j.
```
The unseen label's prospective probability, if any, is assigned in addition. The remainder goes to baseline. For fixed n all probabilities are o(1) uniformly on the finite history tree as δ→0, so this is a valid policy for sufficiently small positive δ. The first introduction, or any new-label introduction while that label is still absent, has normalized factor p/(terminal current budget for that label)≥1/2, because the sum of the earlier smaller powers of 2 is at most the current power. Ratios are taken at the step of the introduction, not against the eventual total budget.

In the sparse limit, multiply the factorial budget path weight by F(A,R) as in the preceding gamma report. On an ordinary step the ratio B for the increment and ratio B y for the stay have y=1−z. The two normalizing weights therefore have total
```
B (1−z/j)^j
```
and, after this factor is removed, the increment probability is exactly z; the hold probability is 1−z. This remains true when the active old label changes. For a fixed schedule of required new arrivals, the ordinary-step law is consequently the elementary Pólya urn with probabilities (R+1)/(m+a+1). Equivalently choose p with density a(1−p)^(a−1) on (0,1), then take independent Bernoulli(p) ordinary steps: the probability of each binary word with R successes is (1)_R(a)_(m−R)/(1+a)_m by the beta integral, with rising factorials. No adaptive independence is assumed for the original experiment; this mixture represents the exactly normalized ordinary weights.

On paths with z≤1/2, the log of the ordinary total is bounded below by
```
1+(A−R−1/2) log(A/(A+1))−z−z²/j ≥ −1/A²−z²/j .
```
For the last inequality expand log(A/(A+1))≥−1/A+1/(2A²)−1/(3A³) and use z=(R+1)/(A+1); the remaining first-order error is nonnegative up to the displayed O(A^−2). At each required new introduction keep m,R fixed: its weight is at least (1−z/j)^j/2≥exp(−1)/2 on these paths. The first arrival has weight at least 1/2 and F(a,0) is bounded below. Thus on paths with Σ z²/j≤1 and no z>1/2, the gamma-weighted mass is at least a dimension-dependent positive constant times the urn law.

## Uniform good paths and the payoff

Keep any schedule in which the ℓ-th label, 2≤ℓ≤h, first appears in the interval of length n/(100h) starting at (ℓ−1)n/h (round endpoints to integers). There are Θ_h(n^(h−1)) choices at every admitted i. Under the urn mixture restrict p to [1/a,(1+1/(100h))/a], which has positive mass bounded below in terms of h as a→∞. Conditional on each such p, with probability 1−o(1) uniformly:
- z never exceeds 1/2. It cannot before m≥a−1; thereafter a binomial tail at least m/2−1 successes is bounded by 2^m p^(m/2−1), summable with a vanishing bound from m≥a−1.
- Each completed long phase has count Θ_h(n/a). For the anytime estimate let the target ordinary count R_* lie between (1−0.6/h)n/a and (1−0.4/h)n/a. The last phase first-arrival time lies near (1−1/h)n; its preceding ordinary count stays below R_* by Ω_h(n/a), and the uncensored final ordinary count exceeds R_* by Ω_h(n/a). Chebyshev's inequality at these deterministic phase boundaries proves all claims, since the expected counts in an order-n phase are Ω_h(n/a) and n/a grows at least as sqrt n. Thus the target is hit in the last phase, all h label counts at the hit are Θ_h(n/a), and its time is Θ_h(n). Terminal use needs only the first count assertion.

Also Σ z²/j≤1 with conditional probability bounded close to one uniformly if L_h is sufficiently large. In the first phase j=1+R, so its expected sum is at most Σ_m(1+mp)/(m+a+1)²=O((1+log n)/a). In each later phase, m starts at order n. If U denotes ordinary successes from the preceding phases and V the successes since this phase began, then j=1+V and (1+R)²≤2(1+U)²+2V². Under the conditional Bernoulli law, U,V are independent; E(1+U)²=O_h((np)²), and for V distributed as Bin(v,p),
```
E[1/(1+V)]=(1−(1−p)^(v+1))/(p(v+1)).
```
Thus the first part sums to O_h(p log n) after division by (A+1)²≥c_h n². For the second part use V²/(1+V)≤V to get O_h(p). Sum the fixed number of phases and use Markov. These estimates concern the full prescribed ordinary word; for a target hit only the cumulative losses up to that hit are needed, which are no larger. The good urn probability is therefore uniformly bounded below, both for terminal and target prefixes.

At either terminal or selected hit time t, put v=h, K=R+h, N=t−h=m+i. The normalized terminal payoff is at least c_h ∏ sqrt(k_i) exp(g_N(R)), by Stirling and
```
g_t(R+h)−g_(t−h)(R)=h+(t−R−h)log(1−h/t) ∈ [0,h].
```
We may drop the baseline denominator (1−Σ A_i/t)^(t−K) since this only lowers the score. On the good paths A=m+a≈_h n, R=O_h(n/a), and R≤A/2 for large n. The excess g_A(R)−g_N(R) is at most (N−A)R²/A²=O_h(1), by integrating the derivative in the horizon parameter and using i≤a². The square-root Stirling prefactor of F is bounded as well, so the normalized payoff divided by F is ≥c_h(n/a)^(h/2). The prior gamma mass comparison now gives this much expectation for every admitted i and schedule (and per target for the anytime case).

For terminal payoffs the schedule events are disjoint. For a target payoff in the anytime case, restrict the original path to no successes after the selected hit. At fixed n those future conditional probabilities tend to one uniformly as δ→0; the observed total rare count at n then uniquely identifies the target. Thus all contributions over i, schedules and targets are disjoint in the original tree, and common finite sparse limits justify summing. There are Θ_h(n/a) target counts in the indicated interval. In either case all small budgets are eventually ≤1 uniformly. The proof uses a single policy for each n, not a collection of policies selected by the target or schedule.

Sum n^(h−1) (n/a)^(h/2) over i for the terminal claim, and n^(h−1) (n/a)^(h/2+1) for the anytime claim. Since a≈sqrt(i), the terminal sum is harmonic for h=4 and the anytime sum harmonic for h=2, retaining Θ(log n) from the admitted range. Above these dimensions restrict i to an interval of length Θ_h((log n)²) at its lower end. This gives the inverse logarithmic factors in the statement and matches the respective upper powers. For terminal h≤3 use the prior independent sparse-phase lower; the binary maximal case is already sharp.

## Binary stopping is strictly cheaper than hindsight

For any genuine stopping time τ≤n, the worst-case critical moment E exp(D_τ) is Θ(n^(5/4)), not the Θ(n^(7/4)) of the full running maximum. Indeed stop the same corrected sparse gamma supermartingale just once, at max(s,τ), for each fixed first hit s. Its sparse payoff factor relative to the gamma potential is at most
```
C sup_(0≤R≤n) sqrt(R+1) exp(−(s−1)R²/(4n²))
≤ C' (n/sqrt(s))^(1/2).
```
Sum over s; the all-zero and time-one parts are bounded. The central regular contribution costs O(sqrt n(1+log n)) because each fixed likelihood grid vector is now sampled once at a bounded stopping time. Reflection treats the other side. The terminal lower at deterministic τ=n is already Θ(n^(5/4)). Conditional vertex rounding preserves the original τ and budget for the general [0,1]-valued case.

## Exact identity controls

The following BigInt checks cover 73,500 urn transitions, 1,624 inverse-binomial means and 46,284 constituent binomial identities. The asymptotic concentration and sparse limits are analytic arguments, not simulations.

```js
let urn=0,mean=0,counts=0;
function C(n,k){let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z}
function rise(a,k){let z=1n;for(let j=0;j<k;j++)z*=BigInt(a+j);return z}
for(let a=1;a<=30;a++)for(let m=0;m<=48;m++)for(let r=0;r<=m;r++){
 let b=rise(1,r)*rise(a,m-r),d=rise(a+1,m);
 if((rise(1,r+1)*rise(a,m-r))*d*BigInt(a+m+1)!==b*rise(a+1,m+1)*BigInt(r+1))throw Error("urn success");
 if((rise(1,r)*rise(a,m+1-r))*d*BigInt(a+m+1)!==b*rise(a+1,m+1)*BigInt(a+m-r))throw Error("urn stay");
 urn+=2;
}
for(let b=2;b<=30;b++)for(let m=0;m<=55;m++){
 let s=0n;
 for(let j=0;j<=m;j++){
  let c=C(m+1,j+1);
  if(c*BigInt(j+1)!==BigInt(m+1)*C(m,j))throw Error("binomial ratio");
  s+=c*BigInt(b-1)**BigInt(m-j);counts++;
 }
 if(s!==BigInt(b)**BigInt(m+1)-BigInt(b-1)**BigInt(m+1))throw Error("inverse count mean");
 mean++;
}
console.log({urn,mean,counts});
```
