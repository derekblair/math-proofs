# Agrawal's two-sided binomial KL conjecture: computer-assisted proof

**Theorem.** For every integer n≥1, p∈[0,1], x∈[0,1), and
K∼Binomial(n,p), with the natural-log Bernoulli divergence d,

    E exp(x n d(K/n || p)) ≤ 2/sqrt(1−x) − 1.

This is exactly [Agrawal's Conjecture IV.1](https://arxiv.org/pdf/1904.02291)
in the final arXiv version. The stronger one-sided Conjecture IV.2
is a separate assertion and is not resolved here. The proof uses
directed computation over continuous parameter boxes, not a sampling
test. It is not yet an end-to-end Lean proof; no priority claim.

## Cover of the entire domain

- **0≤x≤1/8:** [Poisson cubic and interpolation](SMALL-PARAMETER.md).
- **1/8≤x≤5/6:** [Gaussian and sparse Poisson reduction](MIDDLE-COMPACTIFICATION.md)
  proves the bound whenever np(1−p)≥400 or n≥55,000. The new integer
  census below proves every remaining case in this interval.
- **5/6≤x<1:** [centered angular cells and joint endpoints](JOINT-ENDPOINTS.md),
  using the independent upper-bound replay below. Neither the
  sharper variational optimum nor its uniqueness is required.

At p=0,1 the divergence is almost surely zero. At x=0 the inequality
is equality. Reflection reduces all other p to 0<p≤1/2.

## Closing the finite middle region

Let a=1−x, λ=np. The remaining region has 1/6≤a≤7/8, n≤54,999
and λ(1−λ/n)<400. For each integer block L≤n≤H, the feasible λ is
at most the minimum of H/2, 800 and 400+640000/L. The last bound uses
λ=λ(1−λ/n)+λ²/n. Partition [0,cap] by the points (j/64)², rounding
only cap upward where needed. Partition the a interval by multiples
of 1/64. Use the lower endpoint of each a box for the tilted
masses and the upper endpoint for the decreasing target, replacing
the first lower endpoint 1/6 by floor(2¹⁶/6)/2¹⁶.

For k≤L the self-mode mass c_n(k)≤c_L(k); for k>L use 1.
The divergence Y_n(k;λ)=n d(k/n||λ/n) decreases with n at fixed k,λ.
Both monotonicities are proved in the finite-census section of
[MIDDLE-COMPACTIFICATION.md](MIDDLE-COMPACTIFICATION.md). For a given
λ box and k≤H, the smallest Y_H occurs at k if k is inside the box,
or at the nearer endpoint if it is outside. This follows from the
sign of its λ derivative, which is the sign of λ−k.
Thus k≤H contributes at most the c_L bound times the exponential at
the clamped λ and lower a. Indices k>n can only increase this upper
sum. Include k up to min(H,1599); when H≥1600, the same Chernoff
tail as the reduction bounds the omitted mass by 10^−20<2^−64.

The [generator](replay-finite-middle.py) encloses elementary logs
and exponentials using directed decimal arithmetic and the enclosing
neighbors of correctly rounded functions. Only integer enclosures
are sent to the [census checker](replay-finite-middle.cpp).
Log intervals are in units of 2^−40. It computes the deviance from
k log k + (H−k) log(H−k) − k log λ − (H−k) log(H−λ),
with 0 log 0 omitted, using lower logs for gains and upper logs for
subtractions, then clamps the lower bound at zero. At λ=0 only k=0
could use the self-mode case; no log of zero is needed in the checker.

The probability generator sums log-factorial intervals and the
self-mode log formula, then rounds each c_L upward on the 2^−40
lattice. On each box the checker multiplies this bound by an upward
exponential table with entries for exp(−j/1024). Its index is rounded
down and saturated at j=32768, both valid by monotonicity. Products
and sums are exact integers in units of 2^−80. The target is rounded
down using a rational upper bound on sqrt(a_hi) from integer square
root. All logs have magnitude at most 12·2^40, and H≤54999; hence
the raw deviance computation fits in signed 64 bits. Products and
sums use 128 bits. Every comparison is strict after all roundings.

The clean replay checks **210 consecutive n blocks** and
**9,725,504 continuous boxes**. The least certified margin is at least
13,256/1,000,000 over this middle-region census; it is not asserted
as a uniform margin over x outside this region. This closes the
two-sided middle range.

## Independent high-x certificate without the sharp constants

The proof of the basic angular comparison in the
[one-sided kernel report](https://github.com/derekblair/math-proofs/blob/1d0c35c119a0c9c80b59e861bc0de67d3b92bcbb/research/reports/binomial-poisson-sharp-prefactor/README.md)
gives the bound B(T,p)≤L(r)+L(s) in the joint-endpoint argument
by comparing the ratio sin(2t)/sin(2u) with t/u. The only cap needed
here is L(r)≤29/50, which has the following separate proof.

In L's defining integral let H(v)=1−v²+2v² log v. For 0≤r≤5 the
[replay](replay-angular-full-end.py) uses 640 intervals in r and a
1024-cell right Riemann upper sum in v, since H is decreasing and
the integrand increases with v. The r prefactor uses the right
endpoint and r² in the exponent the left endpoint. This proves
L(r)<579/1000. For r≥5, writing t=1−v and integrating the series for
H''(v)=4(1+log v) twice gives

    H(1−t) = 2t² − sum_(j≥1) 4 t^(j+2)/(j(j+1)(j+2)) ≥ (2−t)t².

The coefficients in the sum add to one by telescoping. Thus
H(v)≥3(1−v)²/2 for v≥1/2, and H(v)≥3/8 for v≤1/2 by monotonicity.
The first region contributes at most 1/sqrt(3) by the Gaussian
integral. The other contributes at most 2 exp(−75/8) at r≥5,
because r exp(−3r²/8) decreases there and sqrt(2/pi)<4/5.
Their exact upper enclosure is below 29/50.

In the compact part of the joint endpoint proof, simply use
L(r)+L(s), with each L simultaneously bounded by 29/50 and the
moment polynomial bound. The replay checks 11,682 accepted boxes.
In the unbounded part s≥3, the angular error is below 0.48. When
r≥4/5 use B≤2(29/50) and E≤exp(−16/25)+exp(−9).
When r≤4/5 the replay divides r into 80 rational intervals, uses
B≤29/50+L(r), and E≤min(1,exp(−r²)+exp(−9)); here T≥6/pi>1.
All comparisons are against the same normalized target, with
sqrt(a)≤0.40824830. This redoes the entire high end without any
assumption about a variational optimizer.

## Consequence and replay

For an s-cell multinomial, the conditional split in Agrawal's
Theorem I.3 applies the binomial inequality s−1 times. It gives
the finite-sample MGF upper bound (2/sqrt(1−x)−1)^(s−1) for the
corresponding empirical relative entropy scaled by n. The result
halves the exponent in the singular factor of the earlier
(1−x)^−(s−1) bound as x approaches one, though it still has a
dimension-dependent prefactor.

From this directory, run with Python 3 and a C++17 compiler
with 128-bit integer support:

    python3 replay-small-parameter.py
    python3 replay-large-variance.py
    python3 replay-poisson-middle.py
    python3 replay-finite-middle.py
    python3 replay-angular-full-end.py

These replays check the stated computational inequalities. The
analytic reductions and complete assembly remain to be checked by
the Lean kernel and independently reviewed before a Lean-verified
claim.
