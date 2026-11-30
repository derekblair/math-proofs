# Fixed-gap three-chain limits exclude consecutive two-thirds failure

Start with three chains A of size 2L−1 and X,Y each of size k. Add just
A_(L−d)<X_1 and Y_k<A_(L+d), for a fixed integer d≥1. Put x=X_1,
z=A_L, y=Y_k. Suppose L tends to infinity with k/L→λ in (0,1).
Write r=1−λ. Then

    Pr(x<z)       → 1−r^d
    Pr(x<A_(L−1)) → 1−r^(d−1)
    Pr(x<y)       → 1−r^(2d) [1+2d(1−r)].

The two short comparisons in the triple are equal by reversal. These limits
exclude infinitely many witnesses in this family with Pr(x<z)>2/3,
Pr(x<y)<2/3, and a strict majority order in which x,z,y are consecutive.
Indeed A_(L−1) precedes z by the poset order, so consecutiveness in a strict
majority order forces Pr(x<A_(L−1))<1/2. Taking weak inequalities in the
limits gives r^d≤1/3 and r^(d−1)≥1/2. If d≥3 then
(r^d)^2 ≥ (r^(d−1))^3 ≥ 1/8 > 1/9, impossible. For d=1 or 2,
r^(2d)[1+2d(1−r)] is increasing for r in [0,1]. At r=1/3 for d=1,
or at r=7/12>1/sqrt(3) for d=2, it is already strictly below 1/3.
Lean verifies these inequalities. The argument also excludes infinite
witness sequences for a fixed d and k/L in any compact subinterval of
(0,1), by taking a convergent subsequence.

## Proof of the limits

Use independent uniform coordinates for the three chains, sorting within
each, and condition on the two boundary comparisons. Each resulting rank
order is a uniform linear extension. Let s=A_(L−d), t=A_(L+d), with
s<t. Their joint density, up to a normalizing constant, is

    [s(1−t)]^(L−d−1) (t−s)^(2d−1) [(1−s)t]^k.

Indeed, the first factors are the two backbone order-statistic blocks and
their 2d−1 interior points. All X times are greater than s and all Y times
less than t, giving the two last factors.

Let u=s, v=1−t, g=1−u−v, and define
ell(w)=(L−d−1) log(w)+k log(1−w). In x0=Lg and
w0=sqrt(L)(u−v)/2, subtract 2 ell(1/2) from the exponent. For fixed x0,w0,
Taylor expansion gives the pointwise limit

    ell(u)+ell(v)−2 ell(1/2) → −2(1−λ) x0 −4(1+λ) w0².

A uniform integrable majorant follows from ell''(w)≤−(L−d−1) on (0,1)
and ell'(1/2)=2(L−d−1−k). After change of variables the remaining nonconstant
factor is x0^(2d−1); Jacobian and powers of L cancel under normalization.
Thus the joint density converges in L1 to the product of a gamma density
of shape 2d and rate 2(1−λ) with a centered Gaussian density. In particular
s,t→1/2 in probability. Given s,t, the 2d normalized backbone spacings
have uniform simplex (Dirichlet with all parameters 1) distribution,
independent of s,t. The gamma total and these spacings give 2d independent
exponential spacings of rate 2(1−λ) in the limit: the change of variables
from total and proportions has Jacobian x0^(2d−1).

Conditional on s,t and the backbone spacings, the two side chains are
independent sorted uniform samples on [s,1] and [0,t]. Consequently
L(x−s) and L(t−y) converge jointly to independent exponentials of rate
2λ, independent also of the backbone spacings. For example,
the conditional first survival to a fixed h≥0 is
(1−h/[L(1−s)])_+^k, which tends in probability to exp(−2λh);
boundedness yields joint convergence with the backbone variables.

The first two comparison limits are survival complements, found by taking
the Laplace transform of the sum of the first d or d−1 exponential
backbone spacings at rate 2λ. The case d=1 uses a zero-length sum for the
second comparison. For the last limit, x<y holds when the sum of the two
independent side waiting times is below the total backbone span.
The shape-two gamma survival at h is exp(−2λh)(1+2λh).
Its expectation over the shape-(2d) gamma span gives the claimed expression.
The limiting boundaries have zero probability, including the single
nonzero side wait against a zero-length span when d=1.

## Scope and checks

This is a written limit argument in the specific symmetric family. It is
not a finite all-parameter theorem, does not cover k/L tending to zero or
one, and does not address wider constructions or the unrestricted
conjecture. The standalone Python replay uses exact integer finite chain
interleavings, with discrepancy tending toward the displayed limits on
three representative rays. Lean checks the scalar obstruction only.

## Asymmetric fixed-gap extension

The same exclusion holds for fixed positive distances d1,d2 from the two
anchor vertices to z, not necessarily equal, and distinct side-chain
lengths. Let N be the backbone length, a and b the numbers of backbone
vertices strictly outside the anchors (so a+b=N-d1-d2-1). Suppose
(a,b,k,ell)/N→(A,B,K,J), all positive, with A+B=1 and AB>KJ. The
left/right side lengths are k,ell respectively. The two-anchor density is

    exp(f(s)+g(1−t)) (t−s)^(d1+d2−1),
    f(w)=a log(w)+k log(1−w),  g(w)=b log(w)+ell log(1−w).

On t=s its peak is at c_N=(a+ell)/(a+b+k+ell). At s=c_N,
1−t=1−c_N the two derivatives f' and g' coincide, with common derivative
per N tending to rho=A/c−K/(1−c)>0 for c=(A+J)/(1+K+J).
The sign is exactly AB>KJ. Recenter at this finite-N peak, then use
(N(t−s), sqrt(N)((s+t)/2−c_N)) as coordinates. The same Taylor and
dominated convergence argument applies: the common derivative gives
−rho times the scaled gap, and the second derivative sum gives a strictly
negative quadratic in the center coordinate. Globally f''≤−a and
g''≤−b give an integrable bound. The limiting spacings are therefore
independent exponentials of rate rho. The independent left and right
side waits now have respective rates K/(1−c), J/c.

In units of rho denote the latter rates α,β and their single-gap
survivals r1=1/(1+α), r2=1/(1+β). The two short reversal limits are
r1^d1,r2^d2. The reverse probabilities against the nearest outer backbone
neighbors are r1^(d1−1),r2^(d2−1). Consecutiveness therefore forces both
d1,d2≤2 by the same power inequality. For the equal-gap cases couple both
side waits to iid exponentials at the minimum rate permitted by the two
short thresholds. The previous equal-rate bound then gives outer reversal
strictly below 1/3, since decreasing the rates only increases reversal.

For the mixed case (d1,d2)=(1,2) without loss of generality, α≥2 and
β≥sqrt(3)−1>7/10. Couple to independent exponentials of rates 2 and
7/10. Their sum has survival at h equal to
(2 exp(−7h/10)−(7/10)exp(−2h))/(2−7/10), by convolution.
Taking its expectation at the shape-three, rate-one gamma span yields
[2(10/17)^3−(7/10)(1/3)^3]/(2−7/10)<1/3. Lean checks the
rational inequality and the implication from the quadratic rate bound.
The strict gap contradicts an infinite sequence of finite witnesses.
### The remaining positive-rate regime AB≤KJ

Write G=N(t−s). Even when the derivative rho is nonpositive, perform
the same Taylor expansion centered at c_N on each fixed ray 0≤G≤H.
The factor depending on G tends to G^(d1+d2−1) exp(−rho G).
The negative center quadratic and boundedness of G justify dominated
convergence there, even if exp(−rho G) increases. Consequently for any
fixed 0<M<H the ratio Pr(G≤M)/Pr(G≤H) tends to the ratio of integrals
of this factor over [0,M] and [0,H]. When rho≤0 the latter denominator
grows without bound as H increases. Since Pr(G≤H)≤1, this proves that
G tends to infinity in probability, including sequences approaching the
transition surface at arbitrary speeds.

Both scaled waits N(x−s) and N(t−y) are tight uniformly over s,t:
their conditional survival at h is at most exp(−kh/N) and exp(−ell h/N),
respectively (the allowed single coordinate intervals have length at most 1).
Thus their sum is below G with probability tending to one, so Pr(x<y)→1.
Combining both regimes excludes infinite strict-majority consecutive
witnesses on every fixed-gap ray with positive limiting A,B,K,J.
It does not exclude finite parameter exceptions, growing gap sizes, or
boundary rays with a zero parameter.


If either of K,J is zero and A,B>0, then rho>0 still holds and the
scaled anchor span is tight. The associated side minimum or maximum
cannot reach that span with probability tending to a positive value:
for any fixed M the conditional probability of a hit before M/N is
bounded by k M/[N(1−s)] or ell M/[Nt], and s,t converge to an interior
c. Therefore one short success probability tends to zero. So the
asymptotic exclusion needs positive limiting exterior backbone fractions
but not positive limiting side length fractions. Only the finite side
length ratio regime is treated.
