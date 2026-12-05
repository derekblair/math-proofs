# Exact seed cost for a public readout in the full-share ideal model

This is a defensive interface bound for additive masking, not a claim about
a KEM, a physical leak, or an actual deployment.

Let S,A be independent uniform elements of V=F₂^d, independent of a uniform
b-bit seed U. A deterministic sampler produces one pad R=f(U); a declared
public readout L=L(U) is available before the local observation. Grant the
entire opposite share Y=S+A+R and at most one Boolean observation of A,
with the predicate permitted to depend on the public values. Define
gain as 2^d times the optimum probability of an exact guess of S.

**Result.** If L is balanced on 2^ℓ labels, the minimum seed length for
gain at most 1.5 is exactly d+ℓ. The labels may be independent of the pad;
then this seed length actually achieves gain 1. In contrast, if the
declared public readout contains any nonzero linear parity of the pad,
the gain is exactly 2 at any seed length. So a readout known to be
independent of the hidden pad is materially different from a pad-coordinate
readout.

## Exact guessing functional

Write N=|V| and μ_l for the pad law conditioned on a readout value l.
The value Y is uniform independent of (S,L). For each fixed (l,y), the
Boolean observation partitions the possible values of A into C and its
complement. The conditional reply probabilities as functions of S are a
convolution of μ_l with 1_C and one minus that convolution. Therefore the
sum of the two maximized conditional masses, scaled by N, is 1 plus the
oscillation of this convolution. Optimizing over C and over the two
points attaining its oscillation gives

    gain = 1 + E_l max_Δ TV(μ_l, τ_Δ μ_l).

Indeed for each pair of points the optimum indicator is the set where
their two translates of the pad law differ positively. Every public
branch can attain its own optimum. Granting Y first can simulate any
ordering with just one Boolean observation, so this is the sharp value
for this declared interface.

## Support and seed length

For a pad law with support size M, let O(Δ)=Σ_x min(μ(x),μ(x+Δ)). Then
O(0)=1 and Σ_Δ O(Δ)≤M: the sum equals the double sum over support pairs,
where each minimum is at most the mass of its first coordinate.
Thus some nonzero shift has O(Δ)≤(M−1)/(N−1), and
max TV≥(N−M)/(N−1) for d≥1. If L is balanced, each fiber has
2^(b−ℓ) equally likely underlying seeds, and its pad support has at most
that size. Therefore gain at most 1+η, for 0≤η≤1, requires

    2^(b−ℓ) ≥ N−η(N−1).

At η=1/2 the right side is (N+1)/2, which forces b−ℓ≥d because lengths
are integers. Independent uniform L and R meet the bound. For
unequal fiber sizes n_l the same proof gives the weaker lower
bound 1+max(0,(N−Σ_l n_l²/2^b)/(N−1)); the balanced case above is exact.

If a nonzero pad parity is public, each conditional pad support lies in
one affine hyperplane. Translating by a vector that flips that parity
gives a disjoint support, so its total variation is one. This saturates
the two-answer upper bound regardless of how R was generated.

## Scope and verification

This gives an exact statement for the **full opposite-share, one
old Boolean observation** game. It is stronger observation access
than the bounded interface of the [281-bit spectral certificate](pq-guarded-nonlinear-refresh.md).
It neither falsifies nor strengthens that certificate under its own
assumptions, and does not replace or modify any standardized KEM.
The replay checks 6,648 integer pad laws and 180 parity branches, plus
4,851 integer thresholds. Lean verifies the integer half-gain threshold
from the stated support inequality; the probability and support proof
above is written. No physical or deployed system is modeled.
