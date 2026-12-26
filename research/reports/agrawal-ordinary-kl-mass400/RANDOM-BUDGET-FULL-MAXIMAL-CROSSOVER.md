# The complete binary hindsight KL crossover

Written proof, not Lean-verified or independently reviewed; no priority claim. Let D_t be the binary KL score against realized predictable budgets for arbitrary adapted [0,1]-valued observations. Put T=(1−s)^−1, L=log(en), U=log(eL), x_0=log(L sqrt U). Uniformly up to absolute constants (with harmless threshold overlaps for bounded n),
```
sup E exp(s max_{t≤n} D_t) ≍
  T (L sqrt U)^s              for 1≤T≤x_0,
  L T^(3/2)                   for x_0≤T≤L²,
  T^(3/2) log(en/T)           for L²≤T≤n,
  n sqrt(T)                   for n≤T≤n^(3/2),
  n^(7/4)                     for T≥n^(3/2).
```
At s=1 use the last line. This closes both near-n gaps. Genuine bounded stopping has a different [five-regime profile](RANDOM-BUDGET-CRITICAL-CROSSOVER.md). Earlier lower bounds are the [unstopped rare-block process](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md) through L², [fair-coin crossings](RANDOM-BUDGET-FAIR-COIN-MAXIMAL.md) through n, [regular count-hit overlap](RANDOM-BUDGET-REGULAR-MAXIMAL-LOWER.md) through n sqrt L, and the [sparse process](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md) thereafter.

## Charge the strongly overrepresented minority

Work with Bernoulli data initially. Regular times have both budgets at least one. Call a label favored if its count k≥8A, where A is its budget; write l=t−k, B=t−A. At an evaluated time where a favored minority has count k≤t/2, charge the first time σ_k when its count reaches at least k, both budgets are regular, and t≥2k. That stopping time precedes evaluation and has the same count and no larger budget by monotonicity. The score at fixed k decreases in t and A for A<k. Hence the charged payoff is at least the evaluated one. In the expected upper bound include only stops with exactly k and k≥8A, measurable at σ_k, and sum over k and both possible labels.

Let j be the time the second distinct label appears. Denote by Q,u its budget and count, and use the [normalized weight](RANDOM-BUDGET-REGULAR-ENERGY-UPPER.md) W^rho that shifts that second-introduced label by 0<rho≤1/2. Its [orientation-independent energy](RANDOM-BUDGET-REGULAR-CRITICAL-SHARP.md) implies that the expected weight at the eligible stop from a first time j is at most C w_j exp(−c j k²/n²), where w_j is the initial mass. Indeed the energy there equals (r(1−r))² for r=(u−rho)/(t−rho), and r(1−r)≥c k/n on a favored minority hit in either orientation. The drift estimates and initial bound r_j≤1/(j−rho) are uniform in rho. Any restriction on Q_j is known at j and may be inserted in the optional estimate. Stops before j contribute zero.

Before dropping the shift factor, the same uniform shifted factorial comparison gives
```
exp(D_t)/W_t^rho ≤ C sqrt(k) (u/Q)^rho
```
on these hits, since the symmetric prefactor sqrt(kl/(t−rho)) is O(sqrt k). For a given count k choose rho=min(1/2,k/(4T)). If the second label is favored, then D_t≥k(log(k/A)−1)≥(k/2)log(k/A), as k/A≥8. Therefore (u/Q)^rho≤exp(D_t/(2T)). If the second label is not favored, its count-to-budget ratio is at most one, so the factor is at most one. Either way
```
exp(sD_t)/W_t^rho ≤ C sqrt(k) exp(−c k/T).
```
Changing the deterministic shift across the separate count-hit inequalities makes no change to the underlying process.

## Introductory budgets at most one

The forced-prefix estimate in the normalized-weight report gives initial mass
```
w_j ≤ C E[F_(j−1) p_j Q_j^(rho−1) 1_{Q_j≤1}],
```
where F is the nonnegative forced-first-label likelihood and p_j is the predictable increment of Q. It is at most C per j since p_j≤Q_j and E F≤1. The total is O(1/rho): use the decreasing nonnegative integrand x^(rho−1) restricted to x≤1. Each right-endpoint rectangle p_j f(Q_j) is at most the decrement of the remaining integral from Q_(j−1) to its final bound. Multiply by F_(j−1) and telescope in expectation using predictability of Q_j and the supermartingale property of F. This is a bound for each orientation separately, not a change of observational law. Zero increments at zero budget contribute nothing.

Thus the energy gives Σ_j w_j exp(−c j k²/n²)≤C min(1/rho,n²/k²): use either total charge or the geometric sum with the individual bound. The count-hit upper becomes
```
C Σ_{k=1}^n sqrt(k) exp(−c k/T) min(1+T/k,n²/k²).
```
For T≤n, drop the second cap and sum the two exponentially cut-off powers for O(T^(3/2)). For n≤T≤n^(3/2), use 1+T/k≤2T/k and split at k=n²/T. The first part costs O(T sqrt(n²/T)), the tail O(n²/sqrt(n²/T)); both are O(n sqrt T).

## Introductory budgets above one

For this part use rho=min(1/2,1/L) instead. The shift factor at regular evaluation is at most e, and Q_j^rho≤e at introduction. The initial mass restricted to Q_j>1 is at most C E[F_(j−1) p_j/Q_j 1_{Q_j>1}]. Since Q_j≤j, replace the energy factor exp(−c j k²/n²) by the larger exp(−c Q_j k²/n²). Use the same forced-prefix integral argument with decreasing
```
f(x)=exp(−c x k²/n²)/max(1,x).
```
It gives total weighted mass O(∫_0^∞ f(x) dx)=O(1+log(n/k)), splitting at 1 and n²/k². With exp(−c k/T) from D_t≥ck, the total over count hits is O(T^(3/2) log(en/T)) for T≤n and O(n^(3/2)) for T≥n. The first estimate follows by scaling k by T and summing the integrable square-root and logarithm factors against exponential damping. The second follows by summing with no damping.

## Remaining regular sectors and assembly

A strongly favored empirical majority has D_t≥ct, and its [signed-disparity bound](RANDOM-BUDGET-REGULAR-MAXIMAL-ENERGY.md) gives O(sqrt(t)) critical expected contribution at each deterministic t. Multiply by exp(−ct/T) and sum for O(min(n,T)^(3/2)).

For mixed words with neither count-to-budget ratio ≥8, apply the [small-tilt and mild-ratio grids](RANDOM-BUDGET-REGULAR-MAXIMAL-TILT-SPLIT.md) with constant threshold R=log 128. The small-tilt grid tail is O(sqrt(x+1)(1+log⁺(n/(x+1))) exp(−x)); the large-tilt mild-ratio grid still costs only O(sqrt(x+1)) vectors per shell because its underrepresented budget is at most twice the shell upper endpoint. Integrating gives O(T^(3/2) log(en/T)) for T≤n. For T≥n the [critical fixed-time mild-ratio bound](RANDOM-BUDGET-REGULAR-CRITICAL-SHARP.md) is O(sqrt t); sum for O(n^(3/2)). Constant words contribute O(T) via their forced-prefix martingales or O(n) from summing deterministic critical bounds.

For T≥n^(3/2) use the existing regular critical O(n^(3/2)L^(1/4)) upper and the sharp sparse n^(7/4) estimate. The sparse upper is also within the desired order for L²≤T≤n and n≤T≤n^(3/2). Together with the established moderate upper through L² and the cited lower policies, this proves the profile. Finally apply [conditional vertex rounding](RANDOM-BUDGET-VERTEX-ROUNDING.md) to the unrestricted untruncated convex maximal payoff. No threshold event, orientation, or truncated payoff is assumed convex.
