# Sharp upper/lower-class test for adapted empirical KL

Written proof, not Lean-verified or independently reviewed; no priority claim. This closes the second-order gap left by the [first anytime report](RANDOM-BUDGET-ANYTIME-LIL.md) and gives a more general sharp test.

Fix d≥2, r=d−1, and let D_t be empirical KL against the realized predictable budget for an adapted d-simplex process, as defined in the first anytime report. Let h be nonnegative and nondecreasing on [1,∞), with h(x)=O(log x), and set
```
b_h(t)=r log log t + (r/2) log log log t + h(log log t).
```
If Σ_{j≥1} exp(−h(j)) converges, every adapted process eventually stays below this boundary almost surely. If it diverges, there exists a single adapted categorical process that crosses the boundary infinitely often almost surely. The lower witness may depend on h. In particular all processes have second-order limsup at most r/2+1 after subtracting r log log t and dividing by log log log t; a single process attains it, even crossing the boundary with exact coefficient r/2+1 infinitely often. The theorem does not settle the critical exponential moment.

## Convergent part

Use the finite-horizon maximal tail from the first anytime report at n_j=ceil(exp(exp j)). If a time t in (n_{j−1},n_j] crosses the boundary, then M_{n_j}≥r(j−1)+(r/2)log(j−1)+h(j−1). Because h(j)=O(log j), the grid size per coordinate remains O(exp(j) sqrt(j)). Thus the probability is at most a constant times exp(−h(j−1)). Sum and apply first Borel–Cantelli.

## Gaussian excursion lower bound

Let W be Brownian motion and Z(s)=exp(−s/2)W(exp s), a stationary standard Gaussian process with correlation exp(−|s−t|/2), by direct covariance. For u≥2 and an interval of length L with L u²≥2, sample its grid with spacing u⁻². Let N count samples above u, M be the number of grid points, and p=P(N(0,1)>u). Then M≈L u² and E[N]=Mp. We prove E[N²]≤C(Mp+(Mp)²), uniformly.

For a pair at distance a with correlation ρ, the event that both exceed u implies that the standardized sum exceeds u sqrt(2/(1+ρ)). The standard Mills inequalities, obtained by integration by parts, give a joint probability at most C p exp(−u²(1−ρ)/(2(1+ρ))). For a≤1, 1−ρ≥c a, so the sum over positive near lags for each starting point is O(p) (a u² is the lag index). For 1<a<4 log u the number of lags per point is O(u² log u), each with bound C p exp(−c u²), again O(p) in total. For a≥4 log u, ρ≤u⁻². The bivariate density is bounded by
```
[(2π) sqrt(1−ρ²)]⁻¹ exp(−(x²+y²)/(2(1+ρ))).
```
Integration on x,y≥u and Mills inequalities give joint probability ≤C p² exp(u²ρ/(1+ρ))≤C' p². This proves the second moment bound. Cauchy–Schwarz gives P(N>0)≥c min(1,Mp)≥c' min(1,L u exp(−u²/2)). Constants do not depend on L, u or the interval location.

## Divergent part

Use the infinite common-baseline construction from the first anytime report, but set epoch lengths N_j=ceil(exp(exp(Cj))) with C=log 24, endpoints T_j=Σ_{i≤j}N_i, and reserve r equal phases. In a phase let ell_j=floor(N_j/r), m_j=ceil(ell_j^(2/3)), B_j=floor(ell_j/m_j), and J_j=ceil((1+T_{j−1})^4). Check normalized block counts only for J_j≤b≤B_j and stop after a crossing. The logarithmic interval length is asymptotic to (log B_j)/2: indeed log J_j/log B_j→12 exp(−C)=1/2. The upper endpoint obeys log log B_j=Cj−log 3+o(1). Define u_j by
```
u_j²/2 = log log B_j + (1/2)log log log B_j
         + h(Cj+1)/r + log 3 + 2 .
```
For the Brownian grid take an interval inside [log J_j+1,log B_j−1] and threshold v_j=u_j+3/u_j². Its length L_j≈log B_j, v_j≈sqrt(log log B_j), and v_j²/2=u_j²/2+o(1). The Gaussian excursion lower bound is therefore ≥c_d exp(−h(Cj+1)/r).

For centered iid Poisson(1) sums use [Komlós–Major–Tusnády I, Theorem 1(ii)](https://www.renyi.hu/~major/articles/KMT1.pdf), which applies to this lattice distribution with finite exponential moments. Couple the sums to W at the integers with error at most C_0 log B_j uniformly up to B_j, except on probability O(B_j^−2) by the exponential remainder in that theorem. For a grid time s take b=floor(exp s), in [J_j,B_j]. The centered Gaussian difference W(exp s)/sqrt(exp s)−W(b)/sqrt(b) has variance at most c/J_j by the Brownian covariance. A union bound over O(u_j² log B_j) grid points shows that all these differences are at most u_j⁻² in absolute value except on probability O(u_j² log B_j exp(−c' J_j/u_j⁴)). And C_0 log B_j/sqrt(J_j)≤u_j⁻² for all large j. Thus, outside these failures, a crossing at v_j forces a Poisson-sum crossing at u_j on the retained integer interval. Coupling the original latent Bernoulli counts by the same Poisson coupling as before has additional probability error O(ell_j^−1/3). All errors are o(exp(−h(Cj+1)/r)), since h(Cj+1)=O(log j). Each phase crosses with probability at least c_d exp(−h(Cj+1)/r).

The r phases in each epoch use independent random inputs, as do the epochs, so the event of all phases crossing has probability at least c'_d exp(−h(Cj+1)). Divergence of the series sampled at Cj+1 follows by comparison with the integral of the nonincreasing function exp(−h(x)), which is equivalent to divergence of the integer series. Independent Borel–Cantelli gives infinitely many successful epochs. The tests are based on fresh labels within the epoch, so they do not condition on past data.

On a phase crossing at b, the count and budget satisfy k≥b+sqrt(b)u_j and a≤b+T_{j−1}; as in the first anytime report this contributes at least u_j²/2−o(1) to D at T_j. The error is uniform since J_j≥(1+T_{j−1})^4 and u_j=O(sqrt(j)). Adding r such terms yields
```
D_{T_j} ≥ r log log T_j + (r/2)log log log T_j + h(Cj+1)+2r−o(1) .
```
Here the difference −log 3 in log log B_j has been offset in u_j; log log T_j=Cj+o(1). Monotonicity gives h(Cj+1)≥h(log log T_j) without any continuity requirement. The stated lower follows. Taking h(x)=log x for the lower and h(x)=(1+ε)log x for the upper gives the exact second-order limsup constant. For example h(x)=log x+β log log x (defined monotonely for large x) gives the next classical summability cutoff β=1 under the same conditions.
