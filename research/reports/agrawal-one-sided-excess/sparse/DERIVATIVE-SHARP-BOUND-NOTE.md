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

## Numerical reconnaissance

`node derivative-ratio-scan.js` screens 253,552 points using double precision. The highest sampled ratio is about 0.735756855 near n=1024,p=0.9990262,a=1. The exact equality example above, rather than this grid, establishes the lower bound 2/e on the sharp constant. No global upper bound, exact counterexample search, or Lean verification is asserted here.
