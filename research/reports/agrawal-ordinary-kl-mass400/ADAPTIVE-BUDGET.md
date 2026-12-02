# Adaptive KL moments with a fixed predictable budget

Written reduction and exact finite controls. Not end-to-end Lean and no priority claim. Ordinary sharp binomial input is the [assembled written proof](FULL-ORDINARY.md); the signed input likewise still has a Lean gap.

## Scalar transfer

Let (X_t) be adapted, 0≤X_t≤1, p_t=E[X_t | F_{t−1}]. Assume the pathwise predictable total ∑_{t=1}^n p_t=n p is deterministic. Then E f(∑X_t)≤E f(Bin(n,p)) for any convex f on [0,n].

At a state with partial sum x, m steps remaining and predictable budget R, use the comparison value V(x,m,R)=E f(x+Bin(m,R/m)), with V(x,0,0)=f(x). Along actual histories the remaining budget is predictable and feasible because its future sum equals it almost surely. If the next conditional mean is q, the next budget is R−q and hence does not depend on the outcome of that step. The conditional convex chord bound in X_t gives the same continuation as Bernoulli(q) plus an independent Bin(m−1,(R−q)/(m−1)); Hoeffding's fixed-mean comparison makes this no larger than V(x,m,R). For m=1 the chord comparison is direct. The tower property proves the claim.

With D(x)=n KL(x/n || p), both exp(sD(x)) and D(x)exp(sD(x)) are convex for s≥0: D is convex and nonnegative, and each outer function is convex and nondecreasing on [0,∞). Thus both the binomial MGF bound and the normalized derivative bound with coefficient 2log2 transfer to such adapted bounded trials. The same comparison works with a one-sided score, set to zero on the other side of np; convexity survives the join because the derivative at np is zero. The signed coefficient 2/e then transfers as well. Endpoints p=0 and 1 are deterministic. The independent iid family is included, so the uniform scalar coefficients cannot be reduced by this extension.

## Multinomial transfer without a general multivariate convex-order claim

Let X_t be adapted in the d-category simplex, p_t=E[X_t | F_{t−1}], and ∑p_t=n p almost surely for a deterministic vector p. Let S=∑X_t. For any payoff F(x)=∏_i f_i(x_i) with positive log-convex f_i on [0,n],
```
E F(S) ≤ E F(Multinomial(n,p)).
```
The independent-row comparison follows by pair averaging. For two category vectors u,v, condition on the base count x from the other rows. Let H_ij=F(x+e_i+e_j). Writing r_i=f_i(x_i+1)/f_i(x_i), the matrix H/F(x) is rrᵀ plus diagonal entries f_i(x_i+2)/f_i(x_i)−r_i²≥0. Thus H is positive semidefinite. Replacing u,v by their average w increases the expectation by
```
wᵀ H w − uᵀ H v = (u−v)ᵀ H (u−v)/4 ≥ 0.
```
For the limit argument choose a pair at maximal Euclidean distance on each step. The sum of squared deviations from the fixed mean drops by half the squared distance of the chosen pair. The maximal distance therefore tends to zero, and continuity of the finite-sum expectation in the rows gives the uniform-row comparison. For adapted trials use the multinomial continuation V in the scalar argument. The payoff is convex (its logarithm is separable convex and exp is convex increasing), as is any translate or average of translates. The conditional simplex chord bounds the continuation by one categorical row of vector q, followed by m−1 identical rows of vector (R−q)/(m−1). Pair averaging then proves the supermartingale comparison.

Take f_i(z)=exp(s z log(z/(np_i))) using 0 log 0=0. These are positive log-convex for s≥0. Coordinates with p_i=0 vanish almost surely and can be discarded. This transfers the ordinary multinomial KL MGF bound H(s)^(d−1) from iid trials to the deterministic-budget adapted family, with H(s)=1+2log2((1−s)^(-1/2)−1) and d the number of active categories. It does not give a derivative comparison for general multinomial KL payoffs.

## Why the deterministic budget is necessary

Even n=2 fails if one blindly substitutes a random realized predictable total. Let the first Bernoulli be fair. After failure set p_2=1/4; after success set p_2=3/4. Then A=p_1+p_2 is 3/4 or 5/4. Write K=X_1+X_2. Reflection shows the moment derivative at zero for D=2 KL(K/2 || A/2) is
```
E D = (3/2) log(8/5) + (1/4) log(16/15) > log 2.
```
The inequality is exactly 8^6>15·5^6, i.e. 262144>234375. Consequently the same 2log2 excess coefficient fails at sufficiently small positive tilt under that random replacement. This is not a claim that no bound can hold for random predictable budgets.

### Explicit rational tilt

At s=1/16 the counterexample exceeds the proposed bound by more than 1/12500. Indeed its moment is (3/4)(8/5)^(1/8)+(1/4)(16/15)^(1/16), which exceeds 523/500: the two positive roots exceed 53/50 and 251/250 respectively by integer cross-products. The proposed upper bound is less than 1+(7/5)(1291/1250−1)=13074/12500 since log 2<7/10 (positive exponential series through degree four) and (1−s)^(-1/2)=4/sqrt(15)<1291/1250 (square both positive sides). Since 523/500=13075/12500, this is a specified, strictly positive gap using only rational inequalities and monotonicity of positive roots.

## Controls and scope

An exact integer Bellman control maximized over all quarter-grid categorical policies with deterministic budget, for d=3 and n=1,…,5. For each feasible root budget and three integer product log-convex payoffs, the maximum was below or equal to the exact iid multinomial comparison. It covered 1,605 roots, 265,494 memoized states, and 1,137,510 actions. This arithmetic is a diagnostic, not proof or Lean certification.

The scalar independent comparator is classical: [Hoeffding, On the Distribution of the Number of Successes in Independent Trials](https://doi.org/10.1214/aoms/1177728178). [Bentkus, On Hoeffding’s inequalities](https://doi.org/10.1214/009117904000000360) gives related, but differently stated, martingale tail comparisons. [Pelekis, Ramon, and Wang, On the Bernstein–Hoeffding method](https://arxiv.org/abs/1503.02284) studies related dependence and moment extensions. No claim that the deterministic-budget comparison or its categorical form is the first such formulation; the scoped contribution here is the explicit transfer to this KL bound and the exact obstruction to random-budget substitution.
