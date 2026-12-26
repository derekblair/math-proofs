# A single-coordinate energy closes the high-dimensional critical KL logarithms

Written proof, not Lean-verified or independently reviewed; no priority claim. For the unrestricted adaptive d-simplex critical KL moment, the [previous mixed sector](RANDOM-BUDGET-CATEGORICAL-CRITICAL-ALL-DIMENSIONS.md) left one logarithm outside the [sharp near-vertex laws](RANDOM-BUDGET-CATEGORICAL-SPARSE-SQUARE-ROOT-URN.md). This removes the final gap. **The unrestricted critical terminal, genuine-stopping, and hindsight orders are all exact in every fixed dimension**, including logarithms:

```
d         terminal and genuine stopping      hindsight
2         Θ(n^(5/4))                         Θ(n^(7/4))
3         Θ(n^(5/2))                         Θ(n³ log(en))
4         Θ(n^(15/4))                        Θ(n^(9/2))
5         Θ(n⁵ log(en))                      Θ(n⁶)
≥6        Θ_d(n^((3d−5)/2))                  Θ_d(n^(3(d−1)/2))
```

The last two missing hindsight cases follow by charging the rare-side total count at a genuinely measurable hit rather than summing energies over deterministic times. This supplies an extra half-power of decay in the first nonbaseline arrival time.

## Only the two-regular case can matter

There are two designated regular budgets (both ≥1 at evaluation) and r=d−2 rare budgets ≤1. If at least three budgets are regular, the earlier mixed bound loses a power of n, which absorbs its logarithms. If only one is regular the sparse result already applies. All small times t<d cost a constant depending on d.

If the first observed label is rare, the existing stage charging saves an n factor because that first label appears at t=1; with c=2 the two remaining regular charges together cost O(L²), L=log(en), so the result is O_d(n^(r+(d−1)/2)). If the first observed label is regular, call it b. If the other regular label c has not appeared by evaluation, there is no later regular charge, and the same mixed bound without the log holds. It suffices to consider b first and c later.

Use the old [active-label weight W](RANDOM-BUDGET-CATEGORICAL-CRITICAL-ALL-DIMENSIONS.md) but shift only c, and split by its budget Q at introduction. If Q>1, use the **negative shift** rho_c=−1/2. The ordinary one-step bound is unchanged: all active exponents are positive and the total u=t+1/2 after c appears; at its introduction the extra root ratio is bounded. The first charge is p Q^(−3/2) and costs O(1) by integrating max(1,x)^(−3/2). At termination c's share of the factorial payoff bound shifts from sqrt(k_c) to sqrt(k_c)(k_c/a_c)^(−1/2)=sqrt(a_c)≤sqrt n. The required shifted factorial estimate follows from (3/2)_(k−1)/(k−1)! ≍ sqrt k by summing log(1+1/(2j)). Thus no log on these paths.

For Q≤1 and terminal k_c≤8a_c, use rho_c=1/2, so the initial total charge is O(1) and its terminal shift factor is ≤sqrt 8. It remains only to handle Q≤1 and k_c≥8a_c. For those paths take rho_c=min(1/2,1/L), keeping the terminal shift factor bounded. From now on b itself is not shifted.

## An energy in the leading label's own count clock

At an ordinary branch after time j, where j is the earliest non-b introduction time, let s=k_b≥j−1, a=a_b and X=a/s. For the next step let p=p_b, z be the old normalized mass parameter, and let M be the weighted total of ordinary branches. When M>0 normalize them to a probability law and let Y indicate b. Then
```
π=E[Y]=s p/[z(a+p)],     X'=(a+p)/(s+Y),
E[X'−X]=(p/s)(1−s/[z(s+1)]).
```
All are exact from the active-label weight ratios. Let g be a fixed nondecreasing smooth function with bounded first two derivatives, equal to x for x∈[3/4,3/2], flat for x≤1/2 and x≥2. Set Δ=g(X')−g(X). For all s≥1, |Δ|≤C/s: if X≥4 both sides are in the upper flat part; otherwise the two possible changes of X are O(1/s).

The scalar AM–GM bound gives log M≤−c(z−z_*)² for z∈[1/2,2], z_*=u/(u+1), and log M≤−c_0 elsewhere, uniformly for t≥2. This is the same scalar curvature calculation as the [binary normalization](RANDOM-BUDGET-REGULAR-ENERGY-UPPER.md); 1/u=O(1/s). In the active range X≤4 and z∈[1/2,2], p≤Cπ, since a+p≤5s. For X≤4 the second moment of X'−X is O(π/s²): the no-b increment is p/s, the other increment is O(1/s), and p²≤Cπ. Taylor's theorem and the displayed drift give
```
 E Δ ≤ C[(π/s)|z−z_*|+π/s²],    E Δ² ≤ C π/s².
```
For X≥4 these same inequalities hold because Δ=0. For 0≤λ≤c_1 s, expanding the bounded exponential and absorbing its linear |z−z_*| term into the scalar mass square give
```
 log(M E exp(λΔ)) ≤ C (λ+λ²)π/s²
```
when z∈[1/2,2]. The elementary absorption uses π²≤π.

Correct the weight by multiplying by exp(λ g(X)+D(λ+λ²)/s), with D a fixed sufficiently large constant and λ≥0 fixed along this portion of the path. The correction relative to the next step costs exp(−η Y), η=D(λ+λ²)/(s(s+1)). For c_1 sufficiently small η≤1. Under the intermediate weights exp(λΔ) the probability of Y=1 is at least c'π since |λΔ| is bounded. Thus multiplying by exp(−η Y) subtracts at least c''πη from the log moment, which absorbs the preceding positive term after choosing D. This proves that the total corrected ordinary mass is at most one. For z outside [1/2,2] use the constant negative log mass and |λΔ|≤C c_1; the count correction cannot increase it. When M=0 the ordinary claim is immediate.

At any prescribed new-label arrival after j, b cannot be that label, so its count clock is fixed and X changes by only p/s; the extra weight contributes at most exp(Cλ/s)=O(1). Thus all later first-arrival stage charges remain O(n) or O(L) as before, with only fixed multipliers. This is valid with arbitrary auxiliary filtration information, and allows a genuine bounded stopping time after the last prescribed introduction.

## Apply the ratio energy when the later regular is overrepresented

At time j, k_b=j−1 and a_b≤j, hence g(X_j)≤g(1)+C/(j−1). At eligible evaluation, put K=Σ_(i≠b) k_i. If K is bigger than a constant depending on d, then
```
a_b−k_b = (k_c−a_c) + Σ_rare (k_i−a_i) ≥ 7K/8 − r ≥ K/2.
```
Thus g(X)≥g(1)+K/(2n), including if X is above the linear range. On a dyadic block K_0≤K<2K_0 use δ=K_0/(2n) and λ=ε(j−1)δ. This satisfies the contour constraint λ≤c_1 s throughout. The initial correction cost is exp(O(λ/(j−1)+D(λ+λ²)/(j−1))). The terminal g gain is at least exp(λδ) relative to exp(λg(1)); its positive count correction may be dropped. With fixed small ε the net factor in the upper is O(exp(−c j K_0²/n²)). For bounded K no tilt is needed. The ordinary martingale and first-arrival charge estimates are applied separately for each fixed j and K_0 block, never at a hindsight-defined stop.

Aside from this factor, the payoff coefficient is at most C_d (K+1)^((d−1)/2) relative to W: the leading square-root factor sqrt(k_b/t)≤1, every other count is bounded by K, and c's terminal shift factor is bounded since a_c≥1. Sum the dyadic blocks to get
```
C_d n^((d−1)/2) (j+1)^(-(d−1)/4)
```
per initial mass and product of the later charge bounds. Indeed the powers grow geometrically up to K≈n/sqrt(j+1), then the exponential in the square suppresses them; bounded K is absorbed because j≤n.

If the first non-b arrival at j was rare, its fixed-time cost is at most a constant, leaving later costs O_d(n^(r−1)L). Summing j^(−(d−1)/4) over j≤n then costs at most another O(n/L) for fixed d≥4, so this part is O_d(n^(r+(d−1)/2)). If the first non-b arrival was c, its initial charges w_j are O(1) individually and O(L) in total by ordinary-stage quadrature on budgets ≤1. Later charges cost O_d(n^r). The sum Σ_j w_j (j+1)^(-(d−1)/4) is O_d(1) for d≥6, O(1+log L) for d=5 and O(L^(1/4)) for d=4, splitting the sum at L in the latter two cases. This proves the desired critical mixed estimate at any genuine bounded stop: for d=4 the remaining factor is still lower order than n^(15/4), and for d=5 it is within the desired n⁵ log(en). For d=3 the preceding all-dimension estimate already suffices.

## Hindsight: charge total nonbaseline counts, not deterministic times

In the same overrepresented case, charge each fixed total K to the first time σ_K at which the total non-b count is at least K and both designated budgets are at least one. On a path where that K is evaluated, σ_K precedes evaluation, has exactly the same K and every non-b count is unchanged. Budgets are nondecreasing, so all rare budgets there are at most one and c is again strongly overrepresented. The first label and the order and budgets at first appearance are unchanged for all observed labels. The eligibility test at σ_K only uses its current state. As usual, cap the search by n and discard a failure to hit.

For fixed nonbaseline counts k_i, put A=Σ_(i≠b)a_i. The unchanged-count expression is

```
D(t,a) = Σ_(i≠b) k_i log(k_i/a_i) + (t−K) log((t−K)/(t−A)).
```

At fixed a its time derivative is log y+1−y≤0 for y=(t−K)/(t−A), with t>K and t>A. These inequalities hold at σ_K and thereafter in the comparison, because b has appeared and its budget there is ≥1. At fixed final t, interpolate from the hit budgets to the evaluated budgets; A≤K all along if K is greater than the fixed threshold used above, by the final deficit and monotonicity of all non-b budgets. The derivative in a_i is then y−k_i/a_i≤1; for c it is nonpositive throughout, since k_c≥8 times even its final budget. Increasing the other budgets can therefore increase the score by at most their total increments, at most r. Coordinates with zero counts are continuous at zero budget and obey the same bound. Consequently exp(D at evaluation)≤e^r exp(D at the charged hit). The finitely many small K can be handled by summing their deterministic-time contributions; summing t in that bounded-count case costs at most O_d(n^(r+1)L), which is smaller than n^(r+(d−1)/2+1) for d≥4. This latter bound uses the ordinary first-arrival stage argument without any energy and (K+1)^((d−1)/2)=O_d(1).

At an eligible σ_K apply the ratio estimate with δ=K/(2n) and sum the upper bound over *individual* K, keeping earliest nonbaseline time j fixed. The weighted payoff sum is now

```
Σ_(K≤n) (K+1)^((d−1)/2) exp(−c j K²/n²)
    ≤ C_d n^((d+1)/2) (j+1)^(-(d+1)/4).
```

This follows by a sum-to-integral comparison at scale n/sqrt(j+1). Since (d+1)/4>1 for d≥4, summation over j is bounded using only the individual O(1) initial-charge cap. If the first non-b label was c the later costs are O_d(n^r); if it was rare they are O_d(n^(r−1)L), no larger. Thus the mixed hindsight upper is O_d(n^(r+(d+1)/2)) = O_d(n^(3(d−1)/2)) for every d≥4. The earlier unweighted-in-time expectation bound suffices for all the other mixed sectors. Combining with the near-vertex exact values and the already exact binary and ternary cases proves the table. Conditional vertex rounding transfers only the untruncated convex payoffs with eligibility depending on the original budget path.

## Exact auxiliary check

A rational replay over 59,309 admissible tuples with s≤80, a≤s, p∈{0,1/4,1/2,3/4,1}, and z∈{1/2,7/8,1,3/2,2} checked the exact drift and a second-moment bound for X'−X. The energy proof is analytic and does not use these finite samples.
