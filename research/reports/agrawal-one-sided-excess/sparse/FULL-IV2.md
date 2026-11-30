# Computer-assisted proof of Agrawal’s Conjecture IV.2

**Status.** The written proof below and the directed external computations
cover the entire statement. Lean verifies substantial analytic components,
but it does not yet verify the terminal integer tables or the assembled
unrestricted theorem. This is not a first-to-prove claim.

## 1. Exact statement

[Agrawal, Conjecture IV.2](https://arxiv.org/pdf/1904.02291#page=9)
bounds the moment of the upper branch of the Bernoulli relative
entropy. With n≥1, B~Binomial(n,p), and x=t/n∈[0,1), write
q=np, a=1−x, and D_B(k;q)=n D(k/n || p). The desired moment is

    1 + sum_(k>q) w(k)[exp(x D_B(k;q))−1] ≤ a^(-1/2),

where w(k) is the ordinary binomial mass. The lower branch uses
k<q. Reflection sends (p,k) to (1−p,n−k), swaps the branches,
and preserves the mass and deviance. Thus below we assume p≤1/2
and verify both signs. At p=0 or p=1 the count is deterministic and
the moment is 1. The convention is 0 log 0=0 on attainable counts.

Let m_B(k) be the binomial probability at count k under its own
fit k/n. The exact likelihood identity w(k)=m_B(k) exp(−D_B(k;q))
makes each excess term

    m_B(k) g_a(D_B(k;q)),
    g_a(d) = exp(−ad)−exp(−d).

A count at equality k=q has zero excess.

## 2. Tilt ranges and the normal regime

The [near-one theorem](https://github.com/derekblair/math-proofs/blob/302cf0a550be6cb50094702cbe3c936541517761/research/reports/binomial-angular-kl-half-power/BinomialReflection.lean)
checks a≤1/169 in Lean, including the endpoints p=0,1.
The [half-lattice Gaussian proof](../high-variance/README.md)
checks 0≤x≤168/169 in Lean whenever the standard deviation
sigma=sqrt(np(1−p)) is at least 128. Therefore assume p∈(0,1/2]
and sigma<128. Then q≤2 sigma²<32768.

For x∈[0,1/8], the moment is convex as a sum of nonnegative
exponentials. If its value at x=1/8 is at most 17/16, the chord
from x=0 bounds the moment by 1+x/2≤(1−x)^(-1/2). It remains
to verify the tilted excess on a∈[1/169,7/8] and the stronger
excess bound 1/16 at a=7/8.

The excess is convex as a function of a, too. For each adjacent
pair of the 17 rate nodes, choose the rational tangent
    T_t(a)=1/t−1−(a−t²)/(2t³)
to a^(-1/2)−1. It lies below that target:
writing u=sqrt(a), the difference is (u−t)²(u+2t)/(2t³u).
An allowance at a node is the minimum of incident tangents
(and also 1/16 at the anchor). Thus exact node upper bounds
imply the entire intervening rate interval, not just the listed
nodes. The rational generator is [binomial-rates.py](binomial-rates.py).
Every node allowance T is at least 1/16.

## 3. Tiny positive intensity and n=1

If q≤1/64, the lower sign has only k=0. For n=1 either sign
has at most one tilted count in every parameter range. An atom of
ordinary mass w and its own mode mass 1 has excess
w^a−w ≤ (2/e)(a^(-1/2)−1). This is the checked single-atom
inequality in this draft. At a=7/8 the simpler scalar bound
(1−a)/(e sqrt(a)) < 1/16 gives the needed anchor.

For q≤1/64, n≥2, and the upper sign, use the evaluated
[tiny Poisson-shaped factorial envelope](ALL-TILT-PILOT.md).
It is an upper bound for the finite binomial sum, not a limiting
approximation. The directed replay checks all 17 nodes. It also
checks the anchor budget. This closes the tiny-intensity endpoint.

## 4. The finite sample-size region

For 1≤n≤32 use the [exact rational endpoint/curvature pilot](ALL-TILT-PILOT.md).
For 33≤n≤350 use the [fixed-failure slab replay](SLAB-PILOT.md).
These cover q∈[1/64,n/2] at all rate nodes and the anchor.

For 351≤n≤655359 use the [directed finite binomial cover](FINITE-COVER.md).
It uses the variance intensity cap when appropriate, which does
not remove any p in the low-variance regime. Each successful
slab covers all sample sizes in its integer interval, all
positive real intensities in the closed cells, and all rate nodes.
The signed Chernoff remainder for an omitted k>65536 is justified
in §5 below. The replay completed 65 adjoining slabs and
44,001 intensity boxes (1,496,034 final signed comparisons).
There is no missing finite sample-size interval.

## 5. Uniform large sample sizes

Put M=65536 and assume n≥10M=655360. We already have q≤M/2.
Let D_P(k;q)=k log(k/q)−k+q and m_P(k)=exp(−k) k^k/k!.
The exact split
    D_B(k;q)=D_P(k;q)+D_P(n−k;n−q)
gives D_P≤D_B. For k,q≤M set c=n/(n−M).
The derivative in the fitted intensity t of c D_P(k;t)−D_B(k;t)
is n(M−t)(t−k)/[t(n−M)(n−t)], with minimum of the difference
at k. At k=0 the same deviance inequality follows from
log(n/(n−q))≤n/(n−q)−1. Hence D_B≤c D_P.

For 0≤a≤1, nonnegative d≤D≤cd and c≥1,
    g_a(D) ≤ exp(−ad)(1−exp(−(1−a)cd)) ≤ c g_a(d).
The second inequality is convexity of exp between 0 and
−c(1−a)d. The self-mode comparison gives
m_B(k)≤m_P(k) sqrt(n/(n−k))≤m_P(k) sqrt(c).
Consequently the sum through k=M at every rate node is bounded
by c sqrt(c) times the truncated signed Poisson sum. Both
pointwise inequalities are [checked in Lean](POISSON-COVER.md).

Since c≤10/9, c sqrt(c)≤19/16. The
[Poisson integer replay](POISSON-COVER.md)
bounds each signed sum by (5/6)T at every node on
q∈[1/64,32768]. The transferred sum is therefore at most
(95/96)T.

For k>M, q≤k/2, so
    D_B(k;q) ≥ D_P(k;q) ≥ D_P(k;k/2)
             = k(log 2−1/2) ≥ k/6 ≥ M/6.
The fit monotonicity holds below the observed count.
The logarithmic inequality follows, for example, by using
the positive first term of the atanh series at 1/3.

The signed Chernoff tail for the unweighted deviance at
threshold u is at most exp(−u). Summation by parts gives,
for L=M/6 and 0<a≤1, the bound
    exp(−aL)+(1−a) integral_L^∞ exp(−a u) du
    = exp(−aL)/a
for the tilted probability on deviance at least L. This bound
also bounds the nonnegative signed excess on the omitted counts.
Only the upper sign can have k>M after q≤M/2. At our nodes,
a≥1/169, so this is at most 169 exp(−M/(6*169))≤2^(−56),
using M/(6*169)>64 and e>2. Since T≥1/16, it is less than T/96.
This proves the full node guard. The same tail estimate is
valid when the finite cover clips counts at M; n≥10M was
needed for the transfer factor, not for the tail.

This covers every n≥655360. The node interpolation, small
tilt chord, high tilt theorem and reflection now give the
original statement.

## Verification boundary

The numerical replays are exact integer/rational checks with
exhibited error bounds. There is no Monte Carlo or floating-point
acceptance criterion. The restricted and pointwise analytic
results cited above have standard-axiom Lean receipts. The
full conclusion here uses the external terminal numerical
tables. Lean has not yet certified those tables or the final
unrestricted theorem. Agrawal’s own reflection identity also
deduces IV.1 from this written IV.2 result.
