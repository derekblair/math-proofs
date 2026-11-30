# The two-sided finite binomial KL bound for x ≥ 5/6

Let K∼Bin(n,p), D=d(K/n‖p), x∈[0,1), a=1−x and
T=√(an). For every n≥1 and p∈[0,1], the proof below gives

    E exp(x n D) ≤ 2/√a − 1  whenever  0<a≤1/6.

This is an extension of [Agrawal's Conjecture IV.1](https://arxiv.org/pdf/1904.02291)
to a larger proven interval. The centered mesh already gives x≥13/15. The
improvement uses a joint bound on the endpoint masses and the variational
integral, not a new estimate of its maximum. The one-sided result x≥36/37
is unchanged. This is a written proof with an exact rational comparison, not
an end-to-end Lean result or a resolution below x=5/6.

## Shared variables for the two endpoint masses and the kernel

The [centered-mesh proof](README.md) gives, for n≥2 and 0<p<1,

    √a E exp(x n D) ≤ B(T,p) + √a(h_n + E),
    E = p^(T²) + (1−p)^(T²).

It is enough to show B + √a(1+h_n+E) ≤ 2. The cases n=1 and
p∈{0,1} are as in the centered-mesh proof; for n=1, the endpoint sum
is at most 2^x ≤ 1+x ≤ 2/√(1−x)−1 for all x∈[0,1).

Write β=arcsin √p, r=Tβ and s=T(π/2−β); by reflection assume
r≤s. Then T=2(r+s)/π. Define

    H(v)=1−v²+2v² log(v),    L(u)=√(2/π)u ∫₀¹ exp(−u² H(v)) dv.

Use the [one-sided angular comparison and constant bound](https://github.com/derekblair/math-proofs/blob/1d0c35c119a0c9c80b59e861bc0de67d3b92bcbb/research/reports/binomial-poisson-sharp-prefactor/README.md)
and the [two-sided variational bound](https://github.com/derekblair/math-proofs/blob/12271a886b63c2d73a3919c381cb8dd1fc608a07/research/reports/binomial-two-sided-extremum/README.md)
from the existing independent interval certificates:

    L(u) ≤ C₁=229/400,
    B(T,p) ≤ min(C₂,L(r)+L(s)),  C₂=5429/5000.

The endpoints are not independent of r,s. For 0≤v<π/2,
tan(v)≥v, and then the derivative of tan(v)−v−v³/3 is
tan²(v)−v²≥0. Thus −2 log cos(v)≥v²+v⁴/6. Applying this at β
and π/2−β gives

    E ≤ exp(−r²−r⁴/(6T²)) + exp(−s²−s⁴/(6T²)).

In addition, for T≤1 concavity in p gives E≤2^(1−T²). For T≥1,
each powered probability is at most the probability itself, so E≤1.
Consequently E≤max(1,2 exp(−log(2)T²)) over the whole domain.

## Directed rational enclosures

Let A=1/6 and R=40824830/100000000>√A. Since a≤A, on a box with
T≥T_lo the integer sample size satisfies n≥max(2,ceil(T_lo²/A)).
The centered angular error h_n decreases in n. Its defining integral is

    h_n = 2√(2/π) ∫_(1/√2)^1 (1−v²/n)^(−1/2) dv.

Use the first sixteen terms (j=0,…,15) of the positive binomial
series. The integrated j-th term before the prefactor is

    binom(2j,j) (1−2^(−j−1/2)) / (4^j n^j (2j+1)).

The remaining integral is at most 1/(n^15(n−1)), by bounding the
coefficient binom(2j,j)/4^j and the interval length by one and summing
the resulting geometric series. The replay compares this upper bound
with the earlier uniform radius bound √π/3, and takes the smaller one.

For each interval u∈[u₀,u₁], bound L(u) by C₁ and also by
√(2/π)u₁ times the integral of the order-six upper Taylor polynomial
for exp(−u₀² H(v)). This is an upper polynomial for all nonnegative
arguments, by Taylor's theorem. The integrals are rational moments:
expanding H^j gives a sum of integrals
∫₀¹ v^(2k) log(v)^b dv = (−1)^b b!/(2k+1)^(b+1).
This identity follows by differentiating ∫₀¹ v^t dv=1/(t+1), or by
the substitution v=e^(−z) and integration by parts. The replay
computes them rather than using approximated integration.

For the endpoint bound on a rectangle use lower r,s and upper T
in the quartic exponents, and lower T in the concavity bound.
Each exp(−z) is upper-bounded by the reciprocal of the first eleven
nonnegative Taylor terms for exp(z). All scale constants are rational
bounds, including a Machin-arctangent enclosure for π and the positive
atanh series for log 2.

## Domain coverage

If s≥3 then T≥6/π and the angular error is below 0.48. When r≤3/5,
L(r)≤L(3/5) because the derivative's integrand is
exp(−r²H)(1−2r²H), which is nonnegative for r≤3/5 and 0≤H≤1.
Use E≤1 and B≤C₁+L(3/5) in this tail. If r≥3/5 instead,
use B≤C₂ and E≤exp(−9/25)+exp(−9), dropping the nonnegative quartic
terms. The exact bound in either case is below 2.

For the remaining triangle 0≤r≤s≤3 use all 1/40-square boxes
intersecting it. Bisect both axes of a box only when its safe upper
bound is not yet below 2; discard only boxes strictly outside the
triangle. The proof check is a complete finite interval cover, not a
pointwise sample. [Run the exact rational replay](replay-joint-sixth.py):
11,676 accepted boxes, 1,521 splits and maximum depth four. The
largest accepted upper bound is at most 199999949/100000000.
The two unbounded-tail checks are separate. No new Lean or priority
claim is made.
