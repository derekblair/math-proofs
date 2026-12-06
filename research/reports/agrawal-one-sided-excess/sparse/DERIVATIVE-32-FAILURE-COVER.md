# Sharp derivative bound through 32 expected failures

**Status:** Written reduction and exact external integer replay, not Lean verification. Combined with the [two-count proof](DERIVATIVE-TWO-COUNT-COVER.md), this certifies the sharp normalized upper slope bound 2/e for every positive integer n, p≥1/2 with n(1−p)≤32, and every 0<a≤1. The wider bound in [the derivative note](DERIVATIVE-SHARP-BOUND-NOTE.md) is open. This is a restricted advance on [Agrawal IV.2](https://arxiv.org/pdf/1904.02291#page=9), not a priority claim.

## Endpoint enclosures for an arbitrary count

Write u=1/n, λ=n(1−p), J(z)=−log(1−z)/z with J(0)=1, and F(t)=t exp(−t). In a strip m≤λ≤m+1, use failure counts k=0,...,m; the extra equality term at λ=m has zero deviance. For k>0 and k≤λ,
```
D_k = k log(k/λ) + (λ−k) J(u(λ−k)/(1−ku)),
M_k = (k^k/k!) [product_(j=0)^(k−1)(1−ju)] exp(−k(1−ku)J(ku)).
```
For k=0 use D0=λ J(uλ) and M0=1. The ratio divided by two is sqrt(a) sum_k M_k F(a D_k). The formulas extend continuously to u=0.

Each D_k is increasing in u from the positive series for J. Its derivative in λ is 1/[1−u(λ−k)/(1−ku)]−k/λ≥0. The corresponding fitted mass M_k is also increasing in u. Indeed, its logarithm has power-series coefficient at u^r (r≥1) equal to
```
[k^(r+1)/(r+1) − sum_(j=0)^(k−1) j^r] / r ≥ 0,
```
by comparing the left Riemann sum to the integral of x^r from 0 to k. This follows by expanding the product logarithms and (1−ku)J(ku); all series converge in the checked region. The monotonicity supplies upper M and both score limits from corners. Then F increases to one and decreases after one, allowing an exact upper bound for every product.

## Cover and exact arithmetic

For each integer m=2,...,31 there are two regions. The main box has λ in [m,m+1] and u between zero and 1/[2(m+1)]. If n=2m+1, its odd box covers λ in [m,m+1/2] and a short interval containing the exact reciprocal u. Endpoints in u are rounded outward to rational grid points. Every n with p≥1/2 and λ in the strip either belongs to one of those boxes or has λ=m,n=2m, already included at the right end of the preceding strip. The boundary m=2 comes from the two-count result. All a in [0,1] are covered, and a=0 in the replay is harmless.

Run `node many-count-slope-lower-half.js` (the file tracks a lower failure tail, equivalent to the upper success tail). The 60 parameter regions close in 5,514 boxes, using 5,454 exact bisections. The smallest positive integer numerator slack below the lower bracket on 1/e is 8,943,345,156,956 at scale 2^64. All splitting and acceptance use BigInt. The logarithm and J use positive series with geometric remainder; exp uses a positive series with bounded remainder before reciprocal; square roots are bounded by integer square roots. Recorded splits overlap at their exact endpoints, so no strip point is skipped. All 60 region counts and margins are printed on replay.

The bound on the derivative integrates to the sharp coefficient 2/e for the same restricted one-sided moment. A lower success-branch counterpart follows by reflection. No Lean verifier is supplied for these external checks yet.
