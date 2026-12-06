# The upper subcritical crossover on a categorical near-vertex sector

Written proof, not Lean-verified or independently reviewed; no priority claim. For a fixed baseline and h other labels whose evaluated predictable budgets are at most one, let G be the worst terminal or genuine-stopping moment of exp(sD), and H the worst hindsight moment on eligible times (take zero when none is eligible). Put T=(1−s)^−1 and Q=min(n,T/n). Uniformly for T≥n^(3/2), including critical tilt one by T=∞, the exact orders are:
```
G ≍_h n^(5h/4)                       h≤3
      n⁵ [1+log(Q/sqrt n)]           h=4
      n^(h+1) Q^(h/2−2)             h≥5

H ≍_h n^(7/4)                        h=1
      n³ [1+log(Q/sqrt n)]           h=2
      n^(h+1) Q^(h/2−1)             h≥3.
```
The truly stopped lower is attained at deterministic n. This identifies the scale n², not n^(3/2), at which the high-dimensional restricted moments finish their crossover. It does not settle unrestricted mixed-budget moments at subcritical tilts.

## Upper: fractional shifts that depend on the target count blocks

Work first with Bernoulli vertex outcomes in the h+1 simplex. Fix an ordered list of the v observed rare labels and a dyadic block [K_i,2K_i) for each of their evaluated positive counts. Put B=max K_i. Fix the first rare appearance at time j, and let R be the total old rare increments (excluding all first arrivals). Use the gamma-corrected raw factorial potential from the [near-vertex proof](RANDOM-BUDGET-CRITICAL-GAMMA-POTENTIAL.md), with shift rho_i=min(1/2,K_i/(4T)) on each active rare count. For finite T, each shift is fixed for the entire estimate; use critical bounds by continuity at T=∞, or directly the previously proved critical sector laws.

The weighted AM–GM ordinary-step computation holds for shifted active total R+v−sum rho_i. In its scalar bound only R+v−sum rho_i+1≥R+1 and R+v−sum rho_i+1−(R+1)≤h are required, as in the [shifted crossover argument](RANDOM-BUDGET-CATEGORICAL-CROSSOVER.md). The first-arrival gamma clock stays fixed and the gamma ratio only depends on ordinary increments. Under the usual bounded deterministic correction the total old-or-baseline transition mass is at most one (times with zero probability contribute zero). This corrected weight yields the uniform penalty exp(−c(j−1)B²/n²) in the payoff comparison when B exceeds a dimension-dependent constant: the terminal gamma envelope depends on total old increments R, and R≥B−h. For bounded B use the same bound with adjusted constants.

A specified new rare arrival at budget a' costs at most its step probability p times (a')^(rho_i−1). On an eligible path a'≤1 at every earlier step. Per time the charge is ≤1, and its total across a stage is ≤1/rho_i, by right-endpoint integration of x^(rho_i−1) up to one and telescoping the remaining integral against the ordinary supermartingale. Kill histories that violate the prescribed first-appearance order or exceed the monotone rare budget limit. The stage argument permits an arbitrary genuine bounded stop after the last introduction, and no future appearance times need be prescribed. For the first label at the fixed time j use only its individual cap; for every other label use O(min(n,T/K_i)).

Relative to the gamma potential the payoff coefficient contributes a factor O_h(∏ sqrt(K_i)) times the shift factors ∏(k_i/a_i)^rho_i and the first-time penalty. For each rare label log(k_i/a_i)≥0, and
```
Σ_rare k_i log(k_i/a_i) ≤ D + Σ_rare k_i
```
by the nonnegative Poisson decomposition g(k,a)=k log(k/a)−k+a and nonnegative baseline term g. Thus the product of the shift factors is at most exp((D+n)/(4T)), absorbed by exp(−D/T) at a constant cost because T≥n. The asserted coefficient uses the uniform shifted factorial comparison (`rho_i≤1/2`; no count-dependent constant). Sum in j, using either n or the geometric factor n²/B², to obtain
```
C_h (∏ sqrt(K_i)) min(n,n²/B²) ∏_(i not first) min(n,T/K_i).
```

For hindsight charge the first total rare hit at each fixed total rare count k. At an evaluated sparse time with count k the budgets can only have increased since that hit. The near-vertex surrogate (1−k/t)^(t−k)∏(k_i/a_i)^k_i decreases at fixed counts and differs from exp(D_t) by a factor at most e^(2h) for t≥2h. Its value at the hit is at most exp(D_hit). Small times are handled at fixed d and the count-zero term is bounded. Therefore the same upper applies to each hit as a genuine stop. For the given count blocks there are O_h(B) possible total counts, so the hindsight upper uses the same expression times B.

## Sum the blocks

For fixed B, sum the first count's square-root factors for K_first≤B and bound the other block sums using
```
Σ_(dyadic K≤B) sqrt(K) min(n,T/K) ≤ C n sqrt(min(B,Q)).
```
If T>n² then Q=n and this still holds for B≤n. The terminal upper at maximum block B is at most sqrt(B) min(n,n²/B²) [n sqrt(min(B,Q))]^(v−1), with an additional B in hindsight. Write η=0 for terminal/stopped and η=1 for hindsight. Up to sqrt n it sums to O(n^(5v/4+η/2)). Between sqrt n and Q it is n^(v+1) B^(v/2−2+η) per dyadic B. Beyond Q it has negative exponent −3/2+η and sums to at most the contribution at Q. The middle segment is dominated by the lower endpoint if v/2−2+η<0, is harmonic in dyadic scale when equal, and is dominated by Q if positive. The result increases with v and finite summation over v≤h gives the displayed upper, with bounded v=0 handled separately. For general adapted simplex observations transfer only the final untruncated convex payoff by conditional vertex rounding, preserving the evaluated budgets and any original genuine stop.

## Matching lower: a finite damped balanced urn

Use the [square-root routing policy](RANDOM-BUDGET-CATEGORICAL-SPARSE-SQUARE-ROOT-URN.md) but permit the first rare arrival at each i+1 for i in [0,n/(100h)], rather than only time one. Set its urn offset a=max(a_0,ceil(sqrt(i+1))) for a large fixed a_0. Prescribe the later first arrivals in the same disjoint length-Θ_h(n) intervals used there, leaving all candidate times in those intervals eligible under a single policy. The prospective next-label rate is δ 2^t on all histories, with δ=2^(−5n). After first arrival use x_i=z sqrt(k_i)/(k_i Σ sqrt(k_l)) with z=(R+1)/(m+a+1). On paths with z>1/2 stop spending rare probabilities. On each remaining step an old-label budget grows by at most a factor two, while every newly prospective label accumulates at most δ2^(n+1) prior to its appearance. Thus on all histories every rare budget and rate is 2^(−Ω(n)), and every observed label has budget at least δ. The actual baseline failure factor in the normalization is 1−2^(−Ω(n)) per step, so the total lower mass comparison with the ideal normalized urn remains bounded below uniformly. New-arrival ratios are still at least 1/2 apart from the common old update.

For a fixed schedule, conditional on the beta mixture rate in [1/a,(1+1/(100h))/a], with fixed positive probability the ordinary indicators obey the following uniformly: z≤1/2 throughout; each of the Θ_h(n)-length phases contains Θ_h(n/a) ordinary successes; and after the first later arrival the total ordinary count stays between c_h n/a and C_h n/a. The first condition follows from the same binomial tail sum as in the fixed-offset proof. The others follow by binomial concentration at the finitely many phase endpoints, since n/a≥c sqrt n and counts are monotone. On that latter part z≤C_h/a and K_total≥c_h n/a, so the total square-root routing loss is bounded by n·O_h((1/a²)/(n/a))=O_h(1). The first one-label phase still telescopes exactly. Conditional on the ordinary word, the time in successes to grow a new label to δ_h n/a now has mean O_h(sqrt(δ_h)n/a), using Σ sqrt(k_l)≤sqrt(h K_total)≤C_h sqrt(n/a). Take δ_h small and use Markov and a union bound. Thus all label counts at n, and at the Θ_h(n/a) selected last-phase total-count hits, are Θ_h(n/a) on a normalized event of constant mass. For hindsight the target ordinary count interval [(1−0.6/h)n/a,(1−0.4/h)n/a] again follows by comparing a deterministic last-phase checkpoint at (1−0.75/h)n and n. Only h≥2 is needed for these new lowers.

At these evaluations N=t−h=m+i and A=m+a have order n. The gap g_A(R)−g_N(R) is at most O_h(i R²/n²)=O_h(1) if A<N, and is nonpositive otherwise. This follows by integrating the horizon derivative with R/A bounded away from one, and i≤a². Hence the payoff relative to the normalized weight is Ω_h((n/a)^(h/2)). The actual score is at most C_h n (n/a) on these paths: each positive rare budget is at least δ and counts total O_h(n/a), and the small actual total rare budget keeps the baseline term bounded above (in fact it is nonpositive on these paths for large n). Thus the tilt damping costs only a fixed factor whenever n/a≤C_h Q and T≥nQ.

Retain i in [i_0,n/(100h)] with i_0=max(a_0², c_h (n/Q)^2), choosing c_h small so this interval is nonempty for large n and Q≥sqrt n. Then n/a≤C_h Q. For the terminal lower, schedules are disjoint and each contributes Ω_h((n/a)^(h/2)). For hindsight sum over Θ_h(n/a) targets per schedule while retaining the original event that all later outcomes are baseline, with uniformly bounded-below probability by exponential budget smallness; final count identifies the target and first arrivals identify the schedule, so those original events are disjoint. There are Θ_h(n^(h−1)) later schedules per i. Thus the terms sum to order at least n^(h−1)∑_i (n/sqrt(i))^(h/2+η). The harmonic cases give 1+log(Q/sqrt n), and above their thresholds restrict to a constant-factor interval at i_0 to attain the corresponding Q power. The low-dimensional flat lower orders already hold at T=n^(3/2) by the earlier binary or independent rare-phase constructions and monotonicity (or by using i of order n in this sum when h≥2). This yields the displayed laws uniformly.
