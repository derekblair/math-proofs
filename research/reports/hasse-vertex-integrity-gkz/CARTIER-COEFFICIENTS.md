# Modular algebraic coefficients with a dimension-independent prime exponent

**Follow-up:** [A single p-divisible specialization](ONE-POINT-COEFFICIENTS.md)
reduces the modular bound here further to quasi-linear in p. The
soft-quadratic algorithm remains useful as the interpolation baseline.


**Written theorem.** For the scalar algebraic-series input of
[Adamczewski, Bostan and Caruso, Algorithm 1 and Theorem 7.2](https://adamczewski.perso.math.cnrs.fr/Effective_Christol.pdf)
over the prime field F_p, an arbitrary coefficient of the selected
formal branch can be computed in

```
      f(d,D) · Õ(p²) · (1 + log_p(1+M)) + poly(input bit size)
```

bit operations **after the index digits have been obtained**.
Here d is the number of series variables, D bounds the degree
of the defining polynomial, and M is the largest queried index
coordinate. Supply the defining polynomial, a componentwise
minimal nonzero derivative exponent rho as in their algorithm,
and the complete rectangular branch jet through rho. The
parameterized constant includes the size of this bounded jet
and all saturation and row-forcing precomputation. If the input
uses binary indices, add the cost of converting them to base p;
ordinary repeated division is already polynomial in the binary
index lengths. No dependence on a whole p-by-…-by-p coefficient
box is needed. The same bound also holds for arbitrary rational
series P/Q over F_p with Q(0)≠0, with an additional polynomial
factor in the explicit numerator length if its degree is
unbounded.

The reference Theorem 7.2 uses Õ(p^(d+1)) field operations
per digit with remaining degree parameters fixed. The bound
here changes the prime exponent to two, independent of d,
for this comparison over prime fields. This is an asymptotic
improvement in the characteristic for d≥2, not a practical
benchmark, a claim about extension fields, or an improvement
in the dependence on dimension. The parameter-only constant
may be much larger. Section 7 of the reference explicitly
seeks faster variants with improved characteristic dependence.
The digit identities and branch encoding are theirs; the new
ingredient evaluates only selected power coefficients by the
saturated moment backend. Public primary sources and current
index queries were checked 2026-11-30 UTC. Direct Google
retrieval was unavailable, and research priority is unclaimed.

## Required coefficients of a single polynomial power

For any fixed support of E(v)=∑_a e_a v^a, not necessarily
including an origin unit, lift its exponent columns to
A_a=(a,1). For any requested nonnegative gamma,

```
      [v^gamma] E(v)^(p−1) = −Z_A((gamma,p−1);e)   in F_p.
```

The exponents sum to p−1, so every factorial is invertible
and the leading Wilson factor is −1. Evaluate the lifted
factorial-normalized polynomial in characteristic zero with
integer residues e_a in [0,p−1], using the
[fixed nonnegative configuration lemma](SATURATION.md).
Only after computing the exact value reduce modulo p.
This works on semigroup holes as well, and it does not
presume the individual rational pivots are p-adic units.
Allowed output exponents in each bounded-degree section
give gamma coordinates O_D(p); outside the nonnegative cone
the coefficient is zero.

For rational functions set Q(0)=1. Define the Cartier section
S_r by selecting exponents p a+r with componentwise residues r.
Then S_r(P/Q)=S_r(P Q^(p−1))/Q, since
Q(x)^p=Q(x^p) and S_r(F(x)G(x^p))=S_r(F(x))G(x).
Start from 1/Q and treat an explicit numerator as a sum of
shifted queries to avoid putting its degree in the parameter.
If the current numerator has degree at most deg Q then the new
numerator does too: a contributing exponent p a+r has degree
at most p deg Q. All candidate numerator monomials form a
parameter-only list; for each candidate, compute the selected
coefficients of Q^(p−1), not the dense power. Iterate exactly
one section per base-p digit, from least significant first.
The answer is the remaining numerator's constant coefficient.

For general scalar algebraic F, keep the reference algorithm:
start from numerator y E_y, apply its sections to the product
of the current numerator and E^(p−1), taking the y digit
p−1 at every step, then evaluate the last numerator on the
supplied jet and divide by the selected derivative coefficient.
The reference proves that the intermediate degrees are bounded by
those of E, and that the derivative ratio gives the desired
coefficient. Over a prime field the Frobenius on coefficients
is the identity. Replace only the dense polynomial power and
product: each candidate output monomial requires just
parameter-many coefficients of E^(p−1), from the lift above.
This replacement respects the entire branch-selection input,
including singular derivatives at the original origin.

## An explicit soft-quadratic bit bound per digit

For a fixed matrix, the saturation and generic row-forcing
depth are parameter bounded; let B be the total projected target
margin after saturation, O_A(p), which bounds both path length
and total degree. The number K of integer trial points in the
univariate pole-avoidance curve is O_A(p). At a trial t≤K,
specialized chosen weights and every step parameter have
O_A(log p) bits. At each step the constant-size forcing
equations are linear in the previous moment vector. Choose
independent rows and express only forced reads as row-span
functionals. Dependent rows can be ignored because the actual
previous vector comes from the prior exact polynomial and the
joint equations are consistent on it. The coefficient matrix
uses no previous moment **values**. Thus the map from the old to
the new carried vector is a parameter-size rational matrix,
with numerator entries and a common denominator each of
O_A(log p) bits, by determinants or exact elimination.

Make all O_A(p) matrices of one trial and apply their ordered
product by binary splitting after clearing each small
denominator. At product level j each element has
O_A(2^j log p) bits: matrix summation adds only a fixed
log-size factor per multiplication. There are O_A(p/2^j)
multiplications at that level. With fast integer arithmetic
the total is Õ_A(p) bit operations for this trial, including
the scalar product of denominators. Taking O_A(p) trials costs
Õ_A(p²), even when direct evaluation at the target weights fails.

The interpolation fallback fits the same budget. At integer
weights all exact rational samples have denominator dividing
B!, since every occupancy vector's total degree is at most B.
Scale samples by B! to get integers of O_A(p log p) bits.
The Lagrange denominator for sample t_i is
product_(j≠i)(t_i−t_j); each positive absolute difference
at most K can appear at most twice. Thus these denominators
all divide (K!)² up to sign, another O_A(p log p)-bit common
scale. Computing each such product by binary splitting and
using one exact shared numerator product for the Lagrange values
at zero yields Õ_A(p) bit operations per sample and hence
Õ_A(p²) total. No fraction with a Vandermonde-size denominator
is necessary. This proves the bound, rather than just counting
large rational operations as unit-time. Implementations may use
slower small-instance multipliers without changing the proved
algorithmic option.

## Verification

[The rational replay](cartier-coefficients.py) compares 120
modular coefficient queries to independent exact recurrences,
checks two 181-bit indices by Lucas binomial residues, and
calls actual balanced transport. [The algebraic replay](cartier-algebraic.py)
checks 69 nontrivial digit targets (including singular branches
with either root), two 126-bit indices, and actual transport.
[The binary-split backend](balanced-transport.py) matches 48
exact direct transport instances, checks refusal on a genuinely
free coordinate, tests the common denominator interpolation,
and reproduces a genuine saturation hole. Lean checks digit
splitting and preservation of the numerator-degree bound in
[CartierDigitArithmetic.lean](CartierDigitArithmetic.lean); this is not
an end-to-end formalization of the time bound, the algebraic
branch theorem, or the saturation backend. Run
`bash verify-cartier-coefficients.sh` in the pinned repository.
