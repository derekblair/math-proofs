# A finite-size reduction for Agrawal's two-sided binomial KL conjecture

Let K ∼ Bin(n,p), Y=n d(K/n || p), x∈[0,1), a=1−x, and
σ²=np(1−p). The only parameter region of [Conjecture IV.1](https://arxiv.org/pdf/1904.02291)
not covered by the two endpoint arguments and the proof here is

    1/8 < x < 5/6,   n ≤ 54,999,   0 < np(1−p) < 400.

The argument below covers the middle interval when σ≥20 or n≥55,000,
without any lower bound on p or 1−p. It also covers either one-sided
inequality of Conjecture IV.2 for 1/8≤x≤36/37 when σ≥65. These are
written results with directed computational comparisons, not
end-to-end Lean theorems. No full conjecture or priority claim.

## Normal regime: one split Gaussian on the lattice

By reflection suppose p≤1/2 and put q=1−p. The variance conditions
exclude p=0 and p=1. Put t=|k−np|/σ and r=t/σ. Use the local window
r≤1/3, equivalently |k/n−p|≤pq/3, which excludes endpoints k=0 and n.
Write u=k/n. If u=p+pq r then

    u(1−u)/(pq) = 1 + (1−2p)r − pq r² ∈ [1−r²/4, 1+r].

If u=p−pq r the same expression is
1−(1−2p)r−pq r² ∈ [1−r,1]; the lower bound uses pq r≤2p.
Since the second derivative of d(u||p) in u is 1/[u(1−u)],
integrating twice shows n d(u||p)≥t²/[2(1+r)] on the right and ≥t²/2
on the left. By monotonicity away from p, outside the window on either
side Y≥σ²/24, using the weaker boundary estimate.

The tilted mass with rate b∈(0,1] is c_n(k) exp(−bY), where
c_n(k)=Pr(Bin(n,k/n)=k). The usual two-sided Stirling inequalities
give c_n(k)≤1/sqrt(2πn u(1−u)) for 1≤k<n. For the two-sided MGF choose
b=a on both halves. For either one-sided MGF choose b=a on the tilted
half and b=1 on the other. The contribution at k=np, if integral,
is unchanged by either choice. After extracting 1/(σ sqrt(2π)),
the local summand is bounded by the baseline exp(−bt²/2) plus
σ^−1 times, respectively,

    left:  t exp(−b t²/2),
    right: (t/12 + b t³/2) exp(−3b t²/8).

Here (1−r)^−1/2 ≤1+r and (1−r²/4)^−1/2 ≤1+r²/4≤1+r/12.
For the second bound use (1+s)²(1−s)≥1 for 0≤s≤1/4.
On the right, exp(−bt²/[2(1+r)])−exp(−bt²/2)
is at most (bt²r/2) exp(−3bt²/8). Because b≥a, integrals and
peaks proportional to 1/b and 1/sqrt(b) can be bounded using a.
No pointwise comparison of the correction with its rate-a form
is needed.

For a nonnegative unimodal function on the real line, its sum on a
lattice of spacing h is bounded by h^−1 times its integral plus its
maximum. To see this, keep the largest sampled term and charge each
other term to the interval of length h toward the mode; if an interval
straddles the mode its minimum is at an endpoint. For each correction
term extend by zero to the opposite half, and apply this estimate.
The three integral bounds sum to (26/9)/a, using
∫₀∞ t exp(−c t²)dt=1/(2c) and
∫₀∞ t³ exp(−c t²)dt=1/(2c²). Peak bounds sum to (13/6)/sqrt(a):
use 1/sqrt(a), 1/(6 sqrt(a)) and 1/sqrt(a), by differentiation
(the last uses exp(3/2)>4).

For the baseline, the two half-Gaussians with rates b_− and b_+ meet
with common value and derivative at zero. The midpoint bound for
each lattice cell of length h, proved by integrating the Taylor
remainder against the cell, sums to

    h sum_j G(t_j) ≤ ∫ G + (h²/8) ∫ |G''|.

Indeed the linear term integrates to zero and the absolute kernel
of the remainder at distance s from the midpoint is (h/2−s)²/2.
The absolute curvature integral is at most 2(sqrt(b_−)+sqrt(b_+)),
since on a half-line the first derivative varies from 0 to its
single extremum of magnitude sqrt(b) exp(−1/2) and returns to 0.
The baseline integrals are the elementary Gaussian integrals.

For the discarded region, the usual optimized binomial Chernoff
inequality gives Pr(Y≥v)≤2 exp(−v). Indeed each side of the event is
a binomial tail, whose Chernoff exponent at its threshold count is
Y for that count. Thus for any L>0, integrating the tail of Y gives

    E[exp((1−a)Y) 1_(Y≥L)] ≤ (2/a) exp(−aL),

which also bounds the contribution with either one-sided tilt.
Use L=σ²/24, h=1/σ and 1/sqrt(2π)<2/5. The upper bounds, after
multiplying each MGF by sqrt(a), are its baseline, plus

    E = g + 52/(45 σ sqrt(a)) + 13/(15 σ²)
          + 2 exp(−a σ²/24)/sqrt(a).

For two sides the baseline is 1 and g=a/(5σ²); for one side it is
(1+sqrt(a))/2 and g=(sqrt(a)+a)/(10σ²). The required inequalities
follow if E≤1−sqrt(a) or E≤(1−sqrt(a))/2, respectively.
The [rational replay](replay-large-variance.py) checks them for σ=20
and a∈[1/6,7/8], and σ=65 and a∈[1/37,7/8], respectively. Each
positive error term decreases in σ, so this covers all larger σ.

## Small variance and large n: finite-to-Poisson transfer

Assume p≤1/2 after reflection and 0<σ²<400, so λ=np<800.
For P∼Pois(λ) write Y_P(k)=k log(k/λ)−k+λ, with the zero
convention at k=0. By y log(y/z)≥y−z, Y(k)≥Y_P(k) for every
0≤k≤n, including k=n by continuity. Define c_P(k)=Pr(Pois(k)=k),
with c_P(0)=1. At k<n the ratio of self-mode masses satisfies

    c_n(k)/c_P(k) = [(n)_k/n^k] (1−k/n)^(n−k) exp(k)
                  ≤ (1−k/n)^−1/2.

Here (n)_k is the falling factorial. Indeed log(1−t/n) is concave,
so its integral from 0 to k is at least the composite trapezoid
sum. The left lattice sum equals that trapezoid sum minus
(1/2) log(1−k/n), and the integral equals
−(n−k)log(1−k/n)−k. This proves the ratio comparison, including
k=0 by equality. For n≥55,000 and k<1600 the ratio is below
203/200, checked by squaring. Therefore the contribution of
k<1600 is at most (203/200) times the Poisson MGF.

For either the binomial or the Poisson, k≥1600 and λ≤800 imply
Y(k)≥Y_P(k)≥1600 log(2)−800>300 (omit the first inequality for
Poisson). The Poisson tilted tail also obeys the Chernoff
bound 2 exp(−v) for the two deviance tails, by optimizing the
Poisson Chernoff exponent. Thus for a≥1/6 each truncated tail
contributes at most 12 exp(−50)<10^−20. Both estimates are checked
by elementary lower series bounds on log(2) and exp(5/2).

## Uniform Poisson slack on the middle interval

The [directed replay](replay-poisson-middle.py) checks that over
0≤λ≤800 and 1/6≤a≤7/8 the Poisson MGF is at most

    (197/200) (2/sqrt(a) − 1).

It covers this rectangle in the λ and a coordinates. For each
a-interval use the lower endpoint in the sum and the upper
endpoint for the target. The summand at k equals
c_P(k) exp(−aY_P(k)), so it decreases in a. On each λ-box,
Y_P(k) is minimized at the nearer endpoint if k is outside
the box and at λ=k if k is inside. Thus endpoint and self-mode
values give termwise upper bounds, with the analytic tail covering
all k≥1600.

For independent replay, at a fixed positive λ set
s_k=c_P(k) exp(−a Y_P(k)). The initial term is exp(−aλ);
s_1/s_0=λ^a exp(−(1−a)); for k≥1 the ratio is

    s_(k+1)/s_k = λ^a exp((1−a)[k log(1+1/k)−1])/(k+1)^a.

Self-mode values use a=0 in this same recurrence. Calculations
use directed decimal arithmetic and upper/lower successors
for the [correctly rounded elementary logarithm and exponential](https://docs.python.org/3/library/decimal.html#decimal.Decimal.exp),
not unguarded binary floats. Grid endpoints are exact dyadic
decimals, except a=1/6 rounded down for a valid larger numerator.
The tested target is a lower bound using an integer-square-root
upper enclosure for sqrt(a). The cover checks 41,676 boxes.

For n≥55,000 the transfer factor times the Poisson slack factor is
(203/200)(197/200)=39991/40000<1. Since the target is at least 1,
the binomial truncation tail <10^−20 fits strictly within the
remaining margin. This closes the large-n binomial regime. The
small- and large-x endpoints are covered by the two existing
written proofs in this dossier. A direct treatment of the
remaining finite sample sizes and p range is still required.


## Reducing the finite census across n

Two exact monotonicities allow intervals of integers rather than
separate n values. For fixed k and λ, the complement deviance
Y_n(k)−Y_P(k) is (n−λ)f((n−k)/(n−λ)), where
f(z)=z log(z)−z+1. Taylor integration writes this excess as

    (k−λ)^2 ∫₀¹ (1−v)/(n−λ−v(k−λ)) dv.

It decreases with n, including k=n by the continuous extension.
For fixed k, c_n(k) also decreases with n≥k. In fact the ratio
c_(n+1)(k)/c_n(k) is
(n/(n+1))^n (1+1/(n−k))^(n−k), with the second factor equal to
one at n=k. The inequality follows from the increase of
m log(1+1/m) for positive m, and its limit zero at m=0.

In a block L≤n≤H, use c_L(k) for k≤L and the trivial upper bound
one for L<k≤H. Use the rate exponent from Y_H(k) as a lower
deviance for all n in the block. On a λ interval the minimum
of Y_H(k) is again at λ=k if it is inside the interval, and at
the nearer endpoint otherwise, by differentiating.
These facts supply a candidate interval census, not its outcome.
