# Stability of the deterministic-budget comparison

Written argument, not Lean-verified or independently reviewed. The [deterministic-budget comparison](ADAPTIVE-BUDGET.md) is strict unless the trials really are iid categorical draws (at positive tilt). The following explicit deficits explain how a non-vertex observation or fluctuating conditional means reduce the KL moment.

## Scalar case

Let X_t∈[0,1] be adapted with predictable means p_t and deterministic total ∑p_t=np. Write S=∑X_t and B~Bin(n,p). For any f that is μ-strongly convex (f(x)−μx²/2 is convex), the convex-order comparison applied to this modified function yields
```
E f(B)−E f(S) ≥ (μ/2)∑_t E[X_t(1−X_t)+(p_t−p)^2].
```
Indeed, S−np is the sum of the martingale differences X_t−p_t. Orthogonality, equality of the means, and the deterministic sum of p_t give the displayed difference of variances. For the binary KL score D(x)=n KL(x/n||p), 0<p<1, its second derivative on (0,n) is 1/x+1/(n−x)≥4/n. Consequently f=exp(sD) has μ=4s/n for s>0, and f=D exp(sD) has μ=4/n for s≥0. The latter case is the difference of derivatives of the moment functions, without the front normalization used in the original theorem.

## Categorical case

Let X_t take values in the d-label simplex, p_t be its conditional mean vector, and ∑p_t=np deterministically. Let S=∑X_t and Y~Multinomial(n,p). Restrict to positive p_i, discarding any almost-sure zero coordinates. Extend the score to the nonnegative orthant by D_P(x)=∑[x_i log(x_i/(np_i))−x_i+np_i]. This is nonnegative and agrees with n KL(x/n||p) on ∑x_i=n. Let F=exp(s D_P) for s>0. Then
```
E F(Y)−E F(S) ≥ [(1−exp(−s/n))/2]
 · ∑_t E[1−||X_t||²+||p_t−p||²].
```
To prove this, use the earlier pair-averaging and conditional chord argument on G(x)=F(x)−(μ/2)||x||², μ=1−exp(−s/n). G is convex on the sum-n simplex: the diagonal Hessian of log F is s/x_i≥s/n there on the interior, F≥1, and the outer exponential adds a positive semidefinite term. Since μ≤s/n, the bound follows and extends to the boundary by continuity.

For pair averaging, take any base state x with total n−2. As in the original comparison, the matrix H_ij=F(x+e_i+e_j) is rank-one plus diagonal. Its diagonal remainder is
```
F(x+2e_i) [1−exp(−Δ_i² log F(x))] ≥ 1−exp(−s/n)=μ.
```
Here Δ_i² denotes the second unit forward difference, not a square. It is at least s/n by integrating the second derivative along two unit increments with x_i+2≤n; the result applies at zero by continuity. For tangent vectors v with ∑v_i=0, the pair matrix of (μ/2)||x||² has quadratic form μ||v||², as all terms constant or linear in the pair cancel. The pair matrix for G therefore remains nonnegative on tangent vectors. This is all that pair averaging uses, since the tested difference of row probabilities has coordinate sum zero. The conditional simplex chord also holds for G, so the fixed-budget domination applies. For n=1 there is no pair step; the chord suffices.

Finally, martingale orthogonality gives E||Y||²−E||S||²=∑ E[1−||X_t||²+||p_t−p||²], which proves the deficit. At positive tilt equality forces every X_t to be a vertex almost surely, because a simplex vector has squared norm 1 only at a vertex. It also forces p_t=p almost surely. These constant conditional label probabilities give the iid categorical law by conditioning successive events. Conversely iid draws attain equality. None of the assertions here concerns the random-budget case.
