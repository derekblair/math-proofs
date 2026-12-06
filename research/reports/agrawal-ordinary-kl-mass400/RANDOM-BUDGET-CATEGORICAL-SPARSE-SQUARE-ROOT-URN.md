# Sparse categorical KL lower bounds without logarithmic loss

Written proof, not Lean-verified or independently reviewed; no priority claim. In a (h+1)-label process, pick one baseline and only evaluate paths and times on which each of the h other budgets is at most one. At critical tilt one, the exact restricted terminal and genuine bounded-stopping orders are
```
  Θ_h(n^(5h/4))     for 1≤h≤3,
  Θ(n⁵ log(en))     for h=4,
  Θ_h(n^((3h−2)/2)) for h≥5.
```
The exact restricted hindsight maximum orders are
```
  Θ(n^(7/4))  for h=1,
  Θ(n³ log(en)) for h=2,
  Θ_h(n^(3h/2)) for h≥3.
```
The [existing sparse upper bounds](RANDOM-BUDGET-CRITICAL-POLYA-LOWER.md) and earlier low-dimensional constructions suffice except the lower bounds in the last line of each display. Those had inverse powers of log n. The new idea is to distribute normalized old successes between *all* active labels in proportion to the square roots of their counts, rather than to reset the entire old-success weight onto each new label.

For the unrestricted multivariate model this improves the respective terminal d≥6 and hindsight d≥4 gaps from dimension-dependent powers of log n to a single log(en), using the [joint mixed-sector upper](RANDOM-BUDGET-CATEGORICAL-CRITICAL-ALL-DIMENSIONS.md). It does not remove that last log outside the near-vertex sector.

## One policy and its normalized ordinary law

Fix h≥2 and a sufficiently large absolute integer a (it may depend on h). Let the first designated rare label appear at step one on the paths contributing to the lower bound. Give the next unobserved label in the fixed order the proposed new-arrival probability δ 2^t at step t, with the other unobserved rare labels at zero. If the first trial is not the first rare label one may continue deterministically baseline. In the construction let δ→0 at fixed n, and choose a sufficiently small positive finite δ at the end.

After the first appearance let m be the number of ordinary steps and R the number of old rare successes; exclude all subsequent first appearances from both counters. Let A=m+a and z=(R+1)/(A+1). At an ordinary opportunity, on the active rare label set with counts k_i≥1 and budgets b_i>0, set
```
S = Σ_active sqrt(k_i),   α_i = sqrt(k_i)/S,
x_i = z α_i/k_i,          p_i = b_i x_i/(1−x_i).
```
Add the prospective new-arrival probability and place all residual mass on the baseline. Since z<1 and each x_i≤z, at fixed n there are finitely many paths and all rare probabilities and budgets are O_n(δ); denominators of the rescaling factors do not depend on δ along a fixed history. Thus this is a valid finite policy for small δ, and all rare budgets are at most one on all paths.

Use the [sparse gamma weighting](RANDOM-BUDGET-CRITICAL-GAMMA-POTENTIAL.md) F(A,R) times the ordinary rare factorial potential. Write B=F(A+1,R+1)/F(A,R)=e(A/(A+1))^(A−R−1/2) and y=F(A+1,R)/F(A+1,R+1)=1−z. The common denominator update is P=∏(1−x_i)^(k_i). In the limit δ→0 the ordinary branches have weighted total BP(y+Σ_i k_i x_i)=BP and normalized old-success probability z. Conditional on an old success, its label is drawn with probabilities α_i. Thus the usual Beta(1,a) mixture still makes all ordinary success indicators iid Bernoulli(p) conditionally on p, while each success is routed by a separate draw depending on current counts. At prescribed new arrivals the raw multiplier tends to P times the first-jump charge p_new/(its accrued budget), which is at least P/2 by geometric growth. The gamma clock stays fixed at these arrivals. The first jump itself gives a positive constant weight since δ2 is its whole budget; F(a,0) is bounded below.

## Mass loss is bounded over all n steps

Fix any schedule with the later first appearances in disjoint intervals of length floor(n/(100h)) starting at floor((i−1)n/h) for label i=2,…,h. There are Θ_h(n^(h−1)) such schedules. Under the normalized law restrict p to [1/a,(1+1/(100h))/a], a fixed positive mixture mass. With probability bounded close to one, z≤1/2 on every ordinary prefix: before m<a it holds deterministically, and for later prefixes use the union bound Σ_(m≥a−1) 2^m p^(m/2−1), arbitrarily small by choosing a large. At the first later arrival there have been Θ_h(n) ordinary steps and the ordinary success count is at least c_h n with probability tending to one, uniformly on the mixture interval. That lower bound on the count persists.

Before the first later arrival only one label is active and x=z/(R+1)=1/(A+1). The exact ordinary total is then e(A/(A+1))^(A+1/2), whose logarithm is between −1/[4A(A+1)] and zero. The product costs only an absolute factor, even when a is fixed.

After the first later arrival on good prefixes, K=Σ_i k_i≥c_h n, A≥c'_h n, and
```
Σ_i α_i²/k_i = |J|/S² ≤ h/K.
```
The logarithm of P is at least −z−C z²|J|/S² since x_i≤1/2. The scalar log B−z is at least −C/A² uniformly: expand log(1−1/(A+1)) to second order and use 0≤A−R−1/2≤A. The cumulative losses at all these ordinary steps are O_h(1). The finite number of new-arrival multipliers P/2 are bounded below, since log P≥−2z when x_i≤1/2 (and this also applies at the transition before the second label). Consequently the gamma-weighted mass on the good paths or on evaluated good prefixes is bounded below by a constant times their normalized probability.

## Every new label grows to linear size

Condition on the mixture rate in the interval above and on the word of ordinary successes; routing is still according to α. Up to any desired target count δ_h n for a given label, the chance to route the next ordinary success to it when its count is b is at least sqrt(b/(h n)): by Cauchy–Schwarz S≤sqrt(hK)≤sqrt(h n). The conditional expected number of ordinary successes needed to reach count floor(δ_h n) is at most
```
Σ_(1≤b≤δ_h n) sqrt(h n/b) ≤ C_h sqrt(δ_h) n.
```
To justify this when the conditional finite word has only finitely many successes left, compare its routing up to exhaustion to a separate sequence of independent trials with state-dependent success probabilities sqrt(b/(h n)). The comparison holds until the target or exhaustion, and the separate sequence can continue indefinitely for the geometric waiting-time bound. Monotonicity in b permits the usual uniform coupling. No actual original-law continuation beyond the horizon is needed.

Each label i<h has a whole interval of length Ω_h(n) of exposure before the next first arrival. The last label has such an interval ending at t_*=floor((1−0.75/h)n). Each includes at least c_h n ordinary successes with probability tending to one uniformly in the chosen mixture interval. Take δ_h sufficiently small; Markov and a union bound then show that by t_* all h counts are at least δ_h n with probability arbitrarily close to one given these ordinary count conditions. Here labels already grown cannot shrink; for the first label the same argument applies, or simply count all ordinary successes before the first later arrival. These good routing and loss events have a joint probability bounded below under the normalized law.

For the terminal payoff evaluate at n. For the hindsight lower choose any target ordinary count in
```
[(1−0.6/h)n/a, (1−0.4/h)n/a].
```
Ordinary counts at t_* are below every target and final counts above every target with probability tending to one, by binomial concentration and the chosen narrow mixture interval. The removal of h prescribed jumps changes means by only O_h(1). Thus each target is genuinely hit after t_*, and the counts there are all linear on the good event. For the prefix comparison one can discard all requirements after the evaluated hit; this only enlarges the good event and needs no future condition in the normalized measure-change.

## Payoff size, disjointness, and stopping

At terminal time or such a hit let N=t−h=m (the first rare hit was at step one). The rare factorial comparison gives at least c_h n^(h/2) exp(g_N(R)) times the raw weight; the nonnegative baseline-denominator effect can be discarded. Since A=m+a≥N, g_A(R)≤g_N(R) by monotonicity in the horizon. On the good paths R/A≤1/2, because z≤1/2 implies this. Thus F(A,R)≤C exp(g_A(R)) and every good evaluated payoff is at least c_h n^(h/2) relative to the gamma-normalized weight. This gives that much expectation for each schedule and target; the positive limiting lower transfers to a finite small δ on the finite tree.

The terminal schedules are disjoint. For the running max, after each targeted total hit require that all remaining outcomes are baseline, whose conditional probability tends uniformly to one as δ→0 at fixed n. Then final total rare count identifies the target while the observed first-arrival times identify the schedule, so the payoff events are disjoint in the original measure. There are Θ_h(n) target counts. The lower powers are n^(h−1) n^(h/2)=n^((3h−2)/2) terminal and an extra n in hindsight. They fill exactly the high-dimensional sparse gaps.

Finally the existing near-vertex terminal upper also applies to a genuine bounded stop: split by fixed schedules of rare introductions up to the stop, kill branches violating a schedule, and sample the corrected gamma weight once at that stop (discard histories stopped before the last scheduled introduction). The original envelope uses N=τ−v≤n, and its payoff-to-potential bound is unchanged using the n horizon in the energy penalty. Summing first times and the O_h(n^(v−1)) choices of later times is the same as the terminal proof. The terminal lower already applies. Conditional vertex rounding transfers only the restricted untruncated convex payoff with the budget path and original stopping time held fixed.

## Arithmetic controls

The route inequality S²≥K holds by expansion for all nonnegative real square roots. Checks on 9,072 three-label positive square-count triples confirm its integer form, and 124,750 exact integer instances check the doubled exponent cancellation in the single-label initial phase. Neither check is used in place of the analytic argument.
