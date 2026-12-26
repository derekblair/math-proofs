# Joint relative rank regression and a sharp covariance bound

December 7, 2026. Consequence of the [marked relative rank coupling](MarkedRelativeRankCoupling.md), not a resolution of the 1/3–2/3 or cross-product conjectures. The proofs are written, finite counts replayed; no full Lean proof or priority claim.

For uniform linear extension F, fix x, and write R=F(x), Z=(F(y)−R)_{y≠x}. The marked coupling makes the conditional laws of Z jointly stochastically nonincreasing in R. Hence for any nondecreasing real functions φ of one variable and ψ of the entire relative-rank vector (coordinatewise), on their finite supports,

    Cov(φ(R), ψ(Z)) ≤ 0.                         (1)

Indeed g(k)=E[ψ(Z)|R=k] is nonincreasing by the coupling. The covariance equals Cov(φ(R),g(R)); independent copies R,R' express twice this as E[(φ(R)−φ(R'))(g(R)−g(R'))], which is nonpositive pointwise. In indicators this also gives negative quadrant dependence of R with every increasing relative-rank event.

Taking ψ(Z)=Z_y and φ(R)=R yields Cov(F(x),F(y))≤Var(F(x)). Swap x,y to obtain

    Cov(F(x),F(y)) ≤ min(Var(F(x)),Var(F(y))).     (2)

This implies

    Var(F(x)−F(y)) ≥ |Var(F(x))−Var(F(y))|.

The min-variance upper bound is potentially sharper than the immediate Cauchy–Schwarz upper bound √(Var(x)Var(y)) when variances differ. It complements, rather than uniformly subsumes, the Chan–Pak moment bound on rank products in [Linear extensions of finite posets, Theorem 8.17](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf). We did not establish literature priority.

## Sharp coefficient

The universal coefficient 1 in (2) cannot be lowered. Take the disjoint union of two chains, one of length 2r and the other of any positive length s. A uniform extension is a uniform shuffle. Let k=2r+1, and G_1,...,G_k be the numbers of labels from the second chain in the gaps of the first. These are a uniform composition of s into k ordered nonnegative parts, hence exchangeable, with constant sum s. Let σ²=Var(G_1)>0; for distinct gaps Cov(G_i,G_j)=−σ²/(k−1), since the variance of the sum is zero. The position R_i of the ith label of the first chain equals i+∑_{a≤i} G_a. Consequently, for i≤j,

    Var(R_i)=σ² i(k−i)/(k−1),
    Cov(R_i,R_j)=σ² i(k−j)/(k−1).

Use i=r,j=r+1; the variances are equal and the ratio of covariance to that variance is r/(r+1), tending to 1. This proves asymptotic sharpness using elementary shuffle counting.

## Exact replay

`node relative-rank-covariance-replay.cjs` enumerates literal uniform extensions over 1,600 random naturally ordered DAG fixtures of order 3..8. There are 22,444 distinct-label covariance comparisons, 4,735 with positive covariance; and 2,129,702 integer conditional relative-rank survival comparisons across consecutive nonempty marked ranks in both directions. No failures. All count products use BigInt and no floating-point comparisons. A positive covariance example with unequal variances is predecessor masks [0,0,1,3,13,22,31,121], x=0,y=2, 10 extensions: variance numerators 24,56 and covariance numerator 12, with common denominator 100.

The marked coupling is still a written proof; only its local case arithmetic and reinsertion inequality are kernel checked. These new inequalities are corollaries, not newly solved numbered open problems.
