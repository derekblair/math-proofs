# Sharp derivative bound when at most two counts contribute

**Status.** Written reduction plus exact external integer replay. This is not a Lean check or a result for three or more active counts. It advances the [derivative approach](DERIVATIVE-SHARP-BOUND-NOTE.md) to [Agrawal IV.2](https://arxiv.org/pdf/1904.02291#page=9). No priority claim.

For every positive integer n, p in (0,1) with λ=n(1−p)≤2, and 0<a≤1, the normalized upper derivative satisfies
```
2 a^(3/2) M'(1−a) ≤ 2/e.
```
Hence this gives the stronger one-sided moment bound with coefficient 2/e on the whole upper branch for n=1 and n=2, and for any n when n(1−p)≤2. The exact equality example p=exp(−1/n), a=1 makes the coefficient sharp in that region. Reflection gives the corresponding lower-branch statement.

## Reduction

If λ≤1, only zero failures can contribute, and the one-atom proof in the derivative note applies. For 1≤λ≤2 let u=1/n, let J(z)=−log(1−z)/z with J(0)=1, and write
```
D0 = λ J(u λ)
D1 = −log λ + (λ−1) J(u(λ−1)/(1−u))
m1 = exp(−(1−u) J(u))
F(z) = z exp(−z).
```
Here D0 and D1 are the count deviances and m1 is the fitted probability of one failure. The fitted probability of zero failures is 1. At λ=1 the second term is zero; at λ=2 the count two is excluded. The ratio divided by two is exactly sqrt(a)[F(a D0)+m1 F(a D1)].

Both D0 and D1 increase with u and λ: J is increasing by its positive power series, and the λ derivative of D1 is 1/(1−u(λ−1)/(1−u))−1/λ≥0. The quantity (1−u)J(u)=1−sum_(j≥1) u^j/[j(j+1)] is decreasing, hence m1 is increasing in u. For each parameter box these statements reduce the score and mass enclosures to the endpoints. Then F increases up to 1 and decreases thereafter, so its exact interval maximum is at an endpoint or exp(−1).

For n≥10 and 1≤λ≤11/8,
```
D0 ≤ λ + λ²/[2n(1−λ/n)] ≤ 11/8 + 121/1104 < 3/2.
```
The same upper holds for D1 since D0−D1=log(λ/[m1(1−λ/n)])≥0. Both a^(3/2) D_j exp(−aD_j) are then increasing in a≤1, by differentiation. The paper two-count bound at a=1 in the derivative note closes this strip.

For n=2, m1=1/2, D0=−2 log p and D1=−log(4p(1−p)). If p≤1/256, then D0≥10 and D1≥4 by log 2≥2/3. For a≤4/9, the F≤1/e bound alone gives sqrt(a)(1+1/2)/e≤1/e. For a≥4/9, each F is decreasing on its argument range; the ratio divided by two is at most F(40/9)+F(16/9)/2, which the integer replay bounds strictly below 1/e. The degenerate p=0,1 cases have no excess.

## Exact replay

Run all three independently:
```sh
node two-count-slope-clipped.js large
node two-count-slope-clipped.js medium
node two-count-slope-clipped.js n2
```

- `large`: 0≤u≤1/10, 11/8≤λ≤2, 0≤a≤1; 1,895 leaves.
- `medium`: 1/10≤u≤1/3, 1≤λ≤2, 0≤a≤1; 646 leaves.
- `n2`: u=1/2, 1≤λ≤255/128, 0≤a≤1; 39 leaves plus the separate tiny-p scalar check.

Each split is an exact rational bisection of its parameter box, with no gaps. Verification uses only BigInt at scale 2^64. The minimum integer numerator slack is 18,428,299,676,867 in the large run. The positive power series for J and the atanh series for log each use a geometric tail bound; a positive Taylor series and bounded tail enclose exp before taking its reciprocal. Square roots are enclosed by integer square roots. Floating-point calculations only choose which valid axis to bisect; no float participates in a box acceptance or endpoint inequality. A failure to close throws rather than accepting an unchecked box.
