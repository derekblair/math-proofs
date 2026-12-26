# Complete running-maximum crossover for adaptive categorical KL

Written proof, not Lean-verified or independently reviewed; no priority claim. Let h=d−1 for a fixed d≥2 and let H be the supremum of E exp(s max D_t) for the categorical KL score against realized predictable budgets over adapted d-simplex data. Put T=(1−s)^−1, L=log(en), U=log(eL), X=h log(L sqrt U). Uniformly up to dimension-dependent constants,
```
H ≍ T (L sqrt U)^(h s)             for 1≤T≤X,
    L^h T^(h/2+1)                  for X≤T≤L²,
    T^(h+1/2) log(en/T)            for L²≤T≤n,
    sqrt(n) (nT)^(h/2)             for n≤T≤n^(3/2),
    high-tilt profile              for T≥n^(3/2).
```
The high profile is n^(7/4) for h=1; n³[1+log(Q/sqrt n)] for h=2; and n^(h+1)Q^(h/2−1) for h≥3, where Q=min(n,T/n). At s=1 take Q=n. The first two orders were proved as a [categorical corollary](RANDOM-BUDGET-BINARY-MAXIMAL-CROSSOVER.md); the fourth and fifth are the [middle-high](RANDOM-BUDGET-CATEGORICAL-MAXIMAL-MIDDLE-HIGH.md) and [high-tilt](RANDOM-BUDGET-CATEGORICAL-FULL-HIGH-TILT.md) theorems. The new proof below closes the remaining L²≤T≤n interval. See the [complete genuine-stopping crossover](RANDOM-BUDGET-CATEGORICAL-FULL-STOPPING-CROSSOVER.md) for the different extremal moment without hindsight.

## Partition budgets and counts

For categorical observations on an evaluated path, call a label charged if its budget is at most one or its count is at least eight times its budget. The other labels form the weak regular group. Fix this partition deterministically for each upper-bound summand; eligibility at an evaluated time subsequently checks its stated budget and ratio constraints. At most d labels are tiny. If no weak group exists, the strong regular counts alone exceed t whenever t>8d/7, by summing their budgets at least t−d. Thus the no-group case is a bounded-time contribution. All other bounded small times also cost a fixed dimension-dependent constant by the prior finite-horizon argument. Write v≥1 for the number of weak group labels, w=d−v for the number charged, l for the group's observed count and B for its actual budget. In a shell x≤D_t<x+1, the total charged count K satisfies K≤C_d(x+1), since D_t=Σ g(k_i,a_i), each term is nonnegative, and g≥ck under a strong ratio or when k≥8 with tiny budget.

We use the exact partition decomposition of D into the coarse KL (each charged label separate, weak group combined) and the group's internal KL at total l. Below we approximate only the internal part by a finite deterministic tilt grid.

## Internal grid with a shrinking small-logit interval

Write lambda_i=log[(k_i/a_i)/(k_p/a_p)] for the ideal internal relative tilts, with pivot p and lambda_p=0. Zero counts use lambda=−∞ in this description; the grid rounds them to finite values. If l=0 the internal score is zero and use the zero vector. If 0<t≤C_d'(x+1), choose a maximal count-to-budget ratio pivot, so ideal tilts are nonpositive and rho_p=k_p/a_p≤8. Use v_i=exp(lambda_i/2) and round upwards to mesh O(1/sqrt(x+1)) in [0,1], taking the first positive point for zero. Each coordinate has a_i rho_p≤8t=O_d(x+1).

For later times take C_d' large enough that l≥t/2; hence r_g=l/B≥1/2. Choose a maximal-count pivot, which has ratio rho_p≥l/(v t)≥1/(2v), and still rho_p≤8. Thus all positive relative logits are bounded by a dimension-dependent constant R. Enlarge R to ≥log 64. Negative ideal lambda_i≤−R have k_i/a_i≤1/8, so in the internal Poisson decomposition their budget is r_g a_i≥a_i/2 and they contribute at least a constant times a_i, hence a_i=O_d(x+1). Round those negative logits by the same upward v-grid in [0,exp(−R/2)] (including its endpoint). For the remaining bounded logits use:
- an additive grid of mesh O(1/sqrt n) on |lambda|≤min(R,sqrt((x+1)/n));
- geometrically spaced magnitudes with ratio 1+1/sqrt(x+1) up to R, with signs and endpoints.

The exact internal dual loss at any rounded vector is at most
```
Σ_i a_i rho_p [v_i'^2−v_i²−v_i² log(v_i'^2/v_i²)].
```
This is the inequality log z≤z−1 in the normalizing term, and at v_i=0 the last product is interpreted by continuity. On upward v-grid coordinates each summand is at most C a_i rho_p(v_i'−v_i)^2: scale by v_i'^2 and use 1−y²+2y² log y≤C(1−y)² for 0≤y≤1, from Taylor on [1/2,1] and boundedness elsewhere. On bounded-logit coordinates use the same expression as k_i(e^delta−1−delta)≤C k_i delta² for the bounded error delta. The additive grid bounds this by a constant. The geometric grid also does because k_i min(lambda_i²,|lambda_i|)≤C_d x. For the latter, take the conditional two-cell KL of pivot and i; the pivot count is no smaller than k_i, so the empirical pair proportion q of i is at most 1/2. Its logit-displacement divergence (k_i+k_p)[log(1−q+q exp(−lambda))+q lambda] has curvature ≥c k_i for |lambda|≤1 and grows at least linearly beyond by convexity. The internal score dominates this pair contribution by its own partition decomposition. Since |lambda|≤R on the geometric piece, the loss is bounded.

Consequently one deterministic family of grid vectors for each shell and partition, allowing each pivot choice and the two time cases, has size
```
C_d [sqrt(x+1)(1+log⁺(n/(x+1)))]^(v−1).
```
Each approximating vector loses at most C_d in the internal score. Its logits are bounded above by a fixed constant and its weighted internal budget S=Σ_group a_i exp(lambda_i') satisfies S≤C_d t. On histories with l>0, ideal S*=l/rho_p, and every rounding decreases any coordinate weight by at most a constant factor (the large negative coordinates round upward). Thus l/S≤C_d on a matched vector.

## Absorb the internal tilt into the count weight

For a fixed grid vector treat the weak group as one pseudo-label, with cumulative budget S and count l. Use the [active-label shifted factorial weight](RANDOM-BUDGET-CATEGORICAL-CRITICAL-ALL-DIMENSIONS.md) on the charged labels and pseudo-label, multiplied by exp(Σ_group lambda_i' k_i). At a group transition its actual probability times the new exp factor, summed over group outcomes, is exactly q=Σ_group p_i exp(lambda_i'), which is the predictable increment of S. Thus its old-branch factor is precisely (l−rho)q/(S+q), multiplied by the common denominator update. The ordinary total still obeys the same weighted AM–GM scalar bound ≤1; it only uses the sum of the shifted counts and the associated x_i values, not that the pseudo-budget increments add to one. The new-group jump is bounded by a constant times q/(S+q)^(1−rho). The bound on q itself is constant, but only nonnegativity and q≤S+q are needed.

For the group's first budget at most one take offset 1/2 and pay O(1) by integration of x^(-1/2) up to one. Its payoff factor is sqrt(l)(l/S)^(1/2)/sqrt(t)≤C_d. For first budget above one take offset −1/2, pay O(1) by integration of max(1,x)^(-3/2), and its payoff factor is sqrt(S/t)≤C_d. If the group never appears these factors are absent and the common denominator only helps. Time one has the same bounded stage charges directly from the one-count formula, regardless of its category. In both signs the normalized coefficient is bounded, since the matched tilted coarse payoff for the group is l^l exp(Σ lambda_i' k_i)/S^l; this is why the internal exponential factor is already included in the weight.

For a positive charged count in a dyadic block [J,2J), the cutoff gives log(k/a)≤1+(x+1)/J and k≤C_d(x+1). When its first budget is ≤1 use shift rho=min(1/2,J/(4(x+1))). The terminal shift factor (k/a)^rho is bounded and its first-introduction cost is O(min(n,1+(x+1)/J)) by monotone integral quadrature. A charged label whose first budget exceeds one must be a strong regular; use shift −1/2 to pay constant first charge and obtain the final factor sqrt(a)≤sqrt(k). A label never observed pays no cost. In both cases the combined charge and square-root coefficient are O_d(sqrt J min(n,(x+1)/J)); absorb the added one with J≤C_d(x+1). The sum over dyadic J is O_d(x+1).

Now fix the grid vector, count blocks, introduction order and shift-sign branch choices. Stop at the first eligible shell hit matching them (including the grid-loss test), bounded by n, and discard failure. All eligibility is testable at the hit. The conditional stage quadrature argument followed by a single optional sample gives the above product of initial masses and payoff coefficients, even though the first valid time can use current score information. The payoff exp(D) at this hit is at least exp x; its comparison to the matched weight loses only a fixed constant. Summing the grid and count blocks, and then higher shells to cover all levels, gives for v≥2
```
P(eligible sector max D≥x) ≤ C_d exp(−x)
  · (x+1)^(w+(v−1)/2) [1+log⁺(n/(x+1))]^(v−1).
```
Exponential summation over larger integer shells preserves the order. Tail integration at tilt s, with scaled density exp(−x/T), gives O_d(T^(w+(v−1)/2+1) [log(en/T)]^(v−1)). The scale change uses integrability of powers of x/T times powers of log⁺(T/(x+1)) at the origin. Since w+v=h+1, the exponent is h+3/2−v/2. For v=2 this is exactly the target; for v≥3 the gain T^(v/2−1) absorbs the extra [log(en/T)]^(v−2), because T≥L².

## A single weak label uses count hits instead of a grid

For v=1 there is no internal KL. Let K be the total charged count and A the charged budget. At evaluation A≤K/8+d (the additive term covers tiny budgets). For each K use the first time t≥C_d with total charged count at least K and all declared regular budgets at least one. On any evaluated path of that K it has the same individual charged counts and smaller budgets; every required strong ratio still holds there. At all times used in the comparison, A≤K/8+d and t≥K, so the baseline ratio y=(t−K)/(t−A)≤2 if C_d is large. At fixed budgets increasing time changes the score by derivative log y+1−y≤0; increasing a strong regular budget has derivative y−k_i/a_i≤2−8<0; increasing a tiny budget costs at most 2 through that derivative and their cumulative increases total at most d. Thus the earlier hit payoff dominates the evaluated payoff up to e^(2d). A zero baseline count can be handled by continuity at t=K, and if the baseline never appears at the hit there is no baseline first-stage cost. When it appears, its ratio at the earlier hit is at most two; the same sign-split baseline stage argument as above with lambda=0 gives constant cost.

Apply the joint count weight at each such genuine hit. Each charged positive count has block [J,2J) with shift min(1/2,J/(4T)) if its first budget is ≤1, or offset −1/2 otherwise. For the positive-shift labels the sum of terminal shift logarithms is at most D/(2T)+O_d(1): when log(k/a)≥2 use g≥(k/2)log(k/a) and nonnegativity of all other terms; below two each shift logarithm is bounded. Moreover D≥c K−C_d by the same coarse count bound. Thus after damping there is a factor exp(−c'∑ J/T), separately usable in each dyadic sum. The per-label cost is at most C_d sqrt J(1+T/J), beside damping. For fixed largest block J_* there are O_d(J_*) distinct total counts to charge. All other label sum factors are O(T). The largest one's sum, including the count-hit factor, is
```
Σ_(dyadic J_*) J_*^(3/2) (1+T/J_*) exp(−c J_*/T)
 ≤ C T^(3/2).
```
Thus v=1 costs at most O_d(T^(h+1/2)), with zero-count and bounded-time paths harmless. Adding all partitions, and transferring only the full untruncated convex payoff by conditional vertex rounding, proves the new upper.

## Matching lower with short phases on fair-coin failures

Use the positive-side iid fair-coin process on the entire binary clock. For T≤c_d n, run h−1 disjoint tiny phases of length a sufficiently large constant times T at the start; fit them all before an early fixed multiple of T, and choose c_d small. As in the [middle-high embedding](RANDOM-BUDGET-CATEGORICAL-MAXIMAL-MIDDLE-HIGH.md), add each tiny label only on binary failures in its own phase, keeping the original binary reference and time. In its phase set geometric prospective rates until one success, then stop spending; exponential scale δ=exp(−C_d T) makes all budgets tiny and ensures each retained first success gives Poisson score O_d(T). A binary word with Ω_d(T) available slots in each phase gives conditional tilted expectation Ω_d(T) per tiny label by its disjoint first-jump contributions: q divided by its total prospective budget at the hit is at least 1/2. The event defining these available slots depends only on the binary path; by a Chernoff bound, its complement has probability at most exp(−3T) by choosing large fixed phase lengths.

Evaluate the binary maximum only after all phases. In the [fair-coin grid proof](RANDOM-BUDGET-FAIR-COIN-MAXIMAL.md), start the grid at the larger of the original constant times x and the end of all phases. For x∈[T,2T] this is still a constant times x. With c_d small there are Θ(x log(en/x)) times, and the same pointwise mass, overshoot and pair estimates apply. Thus the positive-side crossing probability remains Ω(sqrt(x) log(en/x) exp(−x)). Subtracting exp(−3T) discards the bad available-slot event without changing its order. Integrating on x∈[T,2T] yields Ω(T^(3/2) log(en/T)). Conditional on each good binary path, at a positive-side binary evaluation the internal complement rescales each extra-label budget downward, exactly as in the middle-high proof. The independent tiny counts therefore multiply its payoff by Ω_d(T^(h−1)). The resulting lower is Ω_d(T^(h+1/2) log(en/T)). For c_d n≤T≤n use monotonicity from T=c_d n, since the target there differs from n^(h+1/2) only by dimension-dependent constants. This closes the full categorical hindsight crossover.
