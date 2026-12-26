# Derivative route, exact boundary attainment, and a stronger open bound

This note concerns [Agrawal's Conjecture IV.2](https://arxiv.org/pdf/1904.02291#page=9). It gives an exact boundary calculation and a separate, stronger sufficient inequality to investigate. It does not claim that inequality for all binomial parameters, establish priority, or count a new conjecture as solved.

For B distributed as Bin(n,p), let q=np, d_k=n KL(k/n || p), and m_k be the probability of count k under its own fitted binomial parameter k/n. The identity P(B=k)=m_k exp(-d_k) gives, for the one-sided moment M,
```
M(0)=1,
M'(x) = sum_(k>q) m_k d_k exp(-(1-x)d_k).
```
Define R(n,p,a) = 2 a^(3/2) M'(1-a), with residual rate 0<a≤1. An upper bound R≤1 suffices for IV.2 by integration. A uniform bound R≤2/e would strengthen the conjecture to
```
M(x) ≤ 1 + (2/e)[(1-x)^(-1/2)-1].
```
Pointwise derivative bounds are sufficient, not necessary for their integrated counterparts.

## Exact sharpness with one active endpoint

For every positive integer n, choose p=exp(-1/n) and a=1. The strict inequality exp(-1/n)>1−1/n gives n−1<q<n. Only k=n contributes, with m_n=1 and d_n=−n log p=1. Thus R(n,exp(-1/n),1)=2/e exactly for every n.

More generally, whenever n−1≤q<n there is just the same endpoint term. For 0<a≤1, put z=a d_n. Since z exp(−z)≤1/e, the ratio is 2 sqrt(a) z exp(−z)≤2/e. This proves the sharp derivative bound for the single-endpoint regime, not the multi-count branch. Equality also rules out lowering the coefficient 2/e in any uniform integrated bound, by differentiating at zero.

## A Poisson two-count control

For X distributed as Poisson(λ), let d_k=k log(k/λ)−k+λ. At a=1 and 1≤λ≤2, the lower half selects counts 0 and 1, except that k=1 contributes zero at λ=1. The sum is
```
E[d_X 1_(X<λ)] = λ exp(-λ) (λ−log λ).
```
Its derivative on 1<λ<2 is exp(−λ)(λ−1)(1−λ+log λ)≤0. Below λ=1 the sum is λ exp(−λ)≤1/e. This does not establish a monotonicity statement beyond λ=2 or for a<1.


## The finite-binomial two-count regime at a=1

Let n≥10, λ=n(1−p)∈[1,2], and r=1−λ/n. In the upper success branch, the equivalent failure count is strictly below λ. The two count contributions are
```
w0 = r^n,          D0 = −n log r,
w1 = λ r^(n−1),    D1 = −log λ − (n−1)log(1−(λ−1)/(n−1)).
```
At λ=1 the second term is zero, and at λ=2 the count 2 also has zero deviance. If S=w0 D0+w1 D1, use D_j=log(m_j/w_j) with m_j independent of λ. Differentiation gives
```
S' = −r^(n−2) [r(D0−1)+(λ−1)(D1−1)].
```
The exact inequalities −log(1−u)≥u+u²/2 and −log(1−u)≥u for 0≤u<1 show that the bracket is at least
```
(λ−1)(λ−1−log λ) + (λ/n)(1−λ/2−λ²/(2n)).
```
For 1≤λ≤3/2 the second term is nonnegative since n≥10, and the first is nonnegative by log λ≤λ−1. For 3/2≤λ≤2, the first is at least 1/24: λ−1−log λ is increasing, and log(3/2)<5/12 from the quadratic lower bound for exp(5/12). The second is at least −4/n²≥−1/25. Thus S does not increase on [1,2] and S(λ)≤S(1)=D0(1) exp(−D0(1))≤1/e. This proves the ratio bound 2/e in the two-count regime at a=1 for n≥10, on paper. It does not extend the result to a<1, n<10 in this regime, or three or more active counts.

## Numerical reconnaissance

`node derivative-ratio-scan.js` screens 253,552 points using double precision. The highest sampled ratio is about 0.735756855 near n=1024,p=0.9990262,a=1. The exact equality example above, rather than this grid, establishes the lower bound 2/e on the sharp constant. No global upper bound, exact counterexample search, or Lean verification is asserted here.
