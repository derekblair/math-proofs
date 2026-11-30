# Agrawal's two-sided binomial KL bound for 0 ≤ x ≤ 1/8

For every integer n ≥ 1 and p ∈ [0,1], let K ∼ Bin(n,p) and
Y = n d(K/n || p). Then

    E exp(xY) ≤ 2/√(1−x) − 1   for 0 ≤ x ≤ 1/8.

This is the other end of the parameter range in [Agrawal's Conjecture
IV.1](https://arxiv.org/pdf/1904.02291), not a resolution of IV.1 or
of the one-sided IV.2. Unlike the high-parameter angular bound, the
argument uses a cubic lower-tail statistic and a mean-sensitive
interpolation. The comparisons are a written proof with a directed
rational replay, not an end-to-end Lean result. No priority claim.

## A uniform mean bound from a Poisson cubic

Write f(z) = z log z − z + 1, with f(0)=1. For z ≥ 0,

    f(z) ≤ (z−1)²/2 + (1−z)_+³/2.

For z ≥ 1, use f''(z)=1/z ≤ 1 and f(1)=f'(1)=0. For 0 < z ≤ 1,
log z ≤ 2(z−1)/(z+1), as the difference of the left side and the
right side has nonnegative derivative and vanishes at one. Thus
f(z) ≤ (1−z)²/(1+z) ≤ (1−z)²(1−z/2). At z=0 use continuity.

Take λ=np, μ=n(1−p), initially both positive. Apply the inequality to
Y = λ f(K/λ) + μ f((n−K)/μ). The quadratic contributions are exactly
(1−p)/2 and p/2, by the binomial variance. For the cubic contributions,
a Bernoulli with mean p is dominated in convex order by a Poisson with
mean p: at every nonnegative integer j, a convex function g satisfies
g(j) ≥ g(0)+j(g(1)−g(0)). Apply this under a Poisson and use its mean.
Replace the n independent terms one by one, conditioning on the others.
For the convex function g(j)=(λ−j)_+³ this gives

    E[(λ−K)_+³]/λ² ≤ b(λ),
    b(λ) := E[(λ−P)_+³]/λ²,  P ∼ Pois(λ).

Use the same argument with n−K and μ. The universal bound b(λ) ≤
37/100 proved below therefore gives E Y ≤ 87/100. At p=0 or 1, Y=0
almost surely, so that bound also holds.

## The Poisson cubic cap

When 0 < λ ≤ 1 only P=0 contributes. Hence b(λ)=λ exp(−λ) ≤ 1/e.
For large λ, the Poisson summation identity E[P h(P)] = λ E[h(P+1)],
with h(j)=(λ−j)_+², gives

    E[(λ−P)_+³] = λ E[h(P)−h(P+1)]
                 ≤ 2λ E[(λ−P)_+]
                 = λ E|λ−P| ≤ λ^(3/2).

Here s_+²−(s−1)_+² ≤ 2s_+ and E[P−λ]=0. Thus b(λ) ≤ 1/√λ,
which is below 37/100 for λ ≥ 15/2.

For each rational grid box [l,u] of length 1/512 covering [1,15/2],
expand

    b(λ) = exp(−λ) [λ + sum_(1≤j<λ) λ^(j−2)(λ−j)^3/j!].

Use u for λ, except in the negative power for j=1 (use l). Include
only j<u and divide by the first 41 nonnegative terms of the series
for exp(l). The [exact rational replay](replay-small-parameter.py) checks
all 3,328 boxes with a largest bound at most 369/1000, as well as the
two tails. No floating point or random sampling is used.

## Interpolation against the conjectured target

Let M(s)=E exp(sY), z=1/4, c=87/100. Since Y≥0, comparing each term
of degree at least two in the exponential series shows that for
0≤x≤z,

    M(x) ≤ 1 + x E Y + (x/z)^2 (M(z)−1−z E Y).

The coefficient of E Y here is x(1−x/z) ≥ 0. Apply E Y≤c and
Agrawal's Proposition II.3 at z, namely M(z)≤1/(1−z), to obtain

    M(x) ≤ 1 + c x + (139/75) x².

The target is at least 1+x+3x²/4+5x³/8 by its positive binomial
series. The difference between this lower polynomial and the MGF
upper bound equals x times

    13/100 + (3/4−139/75)x + 5x²/8.

This quadratic is decreasing on [0,1/8] and positive at its right
endpoint. The replay also checks these comparisons exactly. This
proves the stated interval uniformly in n and p.

Next question: can a direct bound on the second one-sided moment or
a two-parameter interpolation bridge the middle range? The present
proof controls only the sum of the two one-sided means; it does not
bound either one-sided MGF by the conjectured half-power.
