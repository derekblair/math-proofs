# Quadratic one-sided comparison potentials from actual finite posets

The convex-sublattice obstruction to the adjacent-majority 1/3 argument is not the marginal of an exhibited poset. This construction gives a separate family of rigorously attainable limits, with controllable asymmetric comparison penalties. It does not yet yield a 1/3-threshold counterexample or a new balance bound.

Fix d distinguished, mutually incomparable vertices, and let x_i be their coordinates under the uniform order-polytope measure. A bridge from i to j consists of two fresh vertices u,v and relations u<x_i, x_j<v, u<v. Every u is at the bottom, every v at the top, and no directed path joins two distinguished vertices, so the targets remain incomparable. Disjoint bridges and additional single below/above leaves around targets are conditionally independent given x. For one bridge the volume of admissible (u,v) is

    x_i (1-x_j) - (x_i-x_j)_+^2/2.

Indeed start with the rectangle u<=x_i, v>=x_j and remove the triangle u>v, which is absent when x_i<=x_j. This removes only a fraction between 0 and 1/2, since x_i (1-x_j) >= (x_i-x_j)_+ on the unit square. All remaining edges of the poset are just transitive consequences.

## Exact family of achievable limits

Choose nonnegative rational bridge weights w_ij (i≠j), positive rational K_i strictly larger than both incident sums sum_j w_ij and sum_j w_ji, and real drifts theta_i. Along integer N clearing denominators, attach N w_ij bridges. Count each bridge's factor x_i as one below weight and (1-x_j) as one above weight. Add unary leaves until total exponents for x_i and (1-x_i) are

    L_i = N K_i + d_i, U_i = N K_i - d_i, d_i = floor(theta_i sqrt(N)).

The strict incident-sum bounds leave both unary additions nonnegative for all sufficiently large N. Now set y_i=sqrt(N)(x_i-1/2). Relative to the density at x_i=1/2, the unary factor is (1+t_i)^L_i (1-t_i)^U_i with t_i=2y_i/sqrt(N). It tends pointwise to exp(-4 K_i y_i^2 + 4 theta_i y_i). The extra bridge factor per gadget, after its two unary weights, is 1 minus (x_i-x_j)_+^2 / (2 x_i (1-x_j)). Raising it to N w_ij gives the limit exp(-2 w_ij (y_i-y_j)_+^2).

These pointwise calculations also give total variation convergence. For each fixed coordinate and all large N use the exact identity

    (1+t)^L (1-t)^U = (1-t^2)^(N K-|d|) (1+sgn(d)t)^(2|d|).

Since N K-|d|>=N K/2, log(1+z)<=z gives a common integrable bound exp(-2 K y^2+C|y|) for the unary factor. Each extra bridge factor is at most one. Extend the rescaled densities by zero off their rescaled cubes. Dominated convergence applies to their integrals and to the absolute difference from the finite positive limiting density. Consequently the rescaled distinguished vector converges in total variation to the normalized law

    exp(-4 sum_i K_i y_i^2 + 4 sum_i theta_i y_i
        -2 sum_{i!=j} w_ij (y_i-y_j)_+^2).

Here y_i order equals x_i order, and [uniform order-polytope measure](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf) induces a uniform random linear extension. Thus every strict comparison-probability inequality rigorously established for such a limit transfers to actual sufficiently large finite posets. Approximate numerics alone do not establish such an inequality. The stated parameter constraint is essential for this construction; no arbitrary MTP2-law realization is implied.

The Lean companion checks the exact bridge loss bound. The independent replay computes rational rectangle-minus-triangle area by general polygon clipping. The convergence argument is written, not formalized end to end. No publication priority is claimed.
