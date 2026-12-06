# Fast individual rational coefficients modulo a prime power

> **Prior-art update:** [Harvey's deformation recurrence](HARVEY-PRIOR-ART.md) gives an unconditional soft-square-root dependence on the prime for bounded-degree powers of exponent O(p). The algorithm described below is an alternative, not the strongest known prime-exponent comparison.

**Written theorem.** Given an explicit sparse rational power
series P(x)/Q(x) with integer coefficients and p-unit Q(0),
a prime p, precision a≥1, and an arbitrary binary multi-index b,
one can compute its coefficient modulo p^a with a
quasi-linear dependence on the prime p for fixed d,D,a.
Here d is the number of variables and D bounds the total degree
of Q. There are O(1+log_p(1+max b_i)) digit steps after obtaining
the digits. More explicitly, with d,D fixed, a naive supported
window update with fast integer arithmetic costs at most

```
      f(d,D) · Õ(p (a+1)^(2d+3))
```

bit operations per digit for an inverse-denominator query.
An explicit arbitrary-degree numerator is handled by one shifted
query per monomial and polynomial input processing; its degree
is not a parameter. Rational coefficients with p-unit input
denominators can be reduced before starting. The same bound
applies to any **supplied** diagonal or shifted coefficient of
such a rational representation, and thus also to algebraic
series when a p-integral unit-denominator representation is
given (e.g. suitable p-unit Furstenberg representations).
There is no general claim here for algebraic inputs without
that representation or for choosing a prime.

The polynomial-precision Cartier window is already part of the
literature: [Beukers, Theorem 4.1 and Corollary 4.2](https://arxiv.org/abs/2211.15240)
establish linear schemes with denominator bound
L−ceil(L/p)≥a−1. [Rowland–Yassawi](https://arxiv.org/abs/2408.00750)
and [Shvets, §1.4](https://arxiv.org/html/2611.01481v1) study
automatic complexity, which is state cardinality, not the bit
cost of an individual digit transition. The contribution here is
a selected-coefficient characteristic dependence for evaluating
those transitions, without expanding powers supported in
a box of side O(ap) or building the whole automaton. The formula
below is an elementary derivation of a suitable prior-style
window. No priority, optimality or benchmark claim is made.

## A bounded denominator window

Work in Z/p^a and normalize Q(0)=1. Use the ordinary linear
Cartier section S_r that retains exponents p v+r and relabels
them to v (no field Frobenius inverse). Set L=2a and c=ceil(L/p).
Then c≤a and c+a−1≤L. Keep the state as P_t/Q^L
with deg P_t≤LD; the inverse-denominator state begins with
P_0=Q^(L−1). Put Q_p=Q(x^p) and U=Q^p−Q_p, whose
integer coefficients are divisible by p. Since
Q^L=Q^(pc) / Q^(pc−L), a truncated negative binomial expansion
gives the exact congruence

```
  P_t/Q^L = Σ_(0≤j<a) binom(−c,j) P_t Q^(pc−L) U^j / Q_p^(c+j)
               mod p^a.
```

Indeed Q_p is an origin unit, (1+U/Q_p)^(-c) is well-defined
p-adically, and all powers U^j with j≥a vanish at this precision.
Now expand U^j=(Q^p−Q_p)^j. Pull every factor depending
only on x^p through S_r, even over Z/p^a. A term with s copies
of Q^p gives the updated numerator

```
  Σ_(0≤s≤j<a) binom(−c,j) binom(j,s) (−1)^(j−s)
        Q^(L−c−s) S_r(P_t Q^(p(c+s)−L)).
```

All exponents shown are nonnegative. No division by (p) occurs.
The term S_r has degree at most (c+s)D, by taking one p-th
of the input degree (applied to its selected exponents).
Multiplying by the remaining Q factors gives degree at most LD.
Therefore a fixed finite monomial window applies at every digit.
The sums in j can be precombined by s. At the final zero index
return the numerator's constant term because Q(0)=1; zero or
negative shifted targets are handled in the usual way.

## Selected high-power coefficients: multiply by m! before reduction

The powers Q^m required inside S_r have 0≤m≤O(ap). For
a target gamma, lift each monomial a to (a,1). The original
coefficient [x^gamma] Q^m is m! times the normalized lifted
fibre Z((gamma,m);w). A coefficient of that normalized fibre
can have a denominator divisible by p, so the prime-field
argument cannot reduce it directly.

After saturation all extra columns still have positive integral
last height. A saturated occupancy has Σ_j u_j≤m. Consequently
∏_j u_j! divides (Σ_j u_j)! and in turn divides m!.
Thus the **scaled** fibre m!Z is an integral coefficient
polynomial even with nonzero weights on the extra columns.
This is the key stronger property, and means that perturbing
every weight by a multiple of p^a preserves the scaled answer
modulo p^a. Set the extra desired weights to zero as usual and
use the same one-point polynomial minor bound as in
[the prime-field report](ONE-POINT-COEFFICIENTS.md),
but take t=p^a(C+2) rather than p(C+2). This is a
characteristic-zero specialization outside all necessary poles.
Compute the exact rational fibre, multiply it by the exact
integer m!, then reduce the resulting integer. This step uses
neither a p-adic inverse of a factorial nor a prior division by
a possibly nonunit recurrence determinant.

The lifted matrix depends only on the denominator support,
hence d,D; it does not grow with a or p. Relevant gamma
values and lifted path lengths are O_(d,D)(ap). Entry bounds,
weight lengths and the bit-size of the one-point substitution
are O_(d,D)(a log p+log(a+1)); the same is true of each
small rational step matrix after denominator clearing.
Balanced ordered products and a binary product for m!
therefore use Õ_(d,D)(p(a+1)^2) bit time per required
selected coefficient. The numerator support window has size
at most binom(LD+d,d)=O_(d,D)((a+1)^d). The direct digit
formula needs at most a times the square of this number of
selected coefficients; low-degree polynomial products and
modular assembly are cheaper. This yields the displayed
bit bound. Most importantly the algorithm does not require
an exponential in a denominator power such as p^(a−1),
and the exponent of p is independent of dimension.

## Exact reproduction

[The prototype](prime-power-coefficients.py) compares 108
random coefficient targets against an independent exact
rational DP and tests signed, nonmonic-origin and composite
modulus examples. It forces the one-point route in three
cases with m≥p, so m! is genuinely not a unit. Two
end-to-end selected-fibre runs and a separate 201-bit
index test are included. The dense test backend is a small
oracle, not used in the stated complexity. Lean's
[PrimePowerWindow.lean](PrimePowerWindow.lean) verifies
integral factorial scaling, the safe denominator exponent,
and closure of the degree window, not the full algorithm.
Replay with `bash verify-prime-power-coefficients.sh`.
