# Exact coefficients of a selected singular scalar algebraic branch

**Theorem.** Let P(x,y) over the rationals have total degree at most D,
positive y-degree, and be square-free as a polynomial in y over
Q(x). Suppose f∈Q[[x_1,…,x_d]] is a branch with P(x,f)=0.
Supply its Taylor jet through total degree 2D² (or a shorter
complete jet already exposing the first nonzero term of P_y(x,f)).
Then for every prescribed nonnegative multi-index b,
the exact coefficient [x^b]f is computable deterministically in

```
       f(d,D) · poly(input bit size, 1+|b|_1)
```

bit time, with absolute polynomial exponent. There is no requirement
that P_y(0,f(0)) be nonzero. The input is promised to specify the
jet of an actual rational formal branch; this is not an algorithm
for deciding whether an arbitrary proposed jet extends to a branch.
The parameterized bound uses the value of |b|_1, not its binary size.

The rational diagonal representation of general algebraic series
goes back to [Denef–Lipshitz (1987)](https://doi.org/10.1016/0022-314X(87)90095-3).
See also [Adamczewski and Bell (2013)](https://www.numdam.org/item/ASENS_2013_4_46_6_963_0/)
and [Rowland and Yassawi](https://arxiv.org/abs/1310.8635).
Here we give a one-chart quantitative reduction for a **single arbitrary
target** from a bounded branch jet. It uses one call to the
[arbitrary rational coefficient algorithm](RATIONAL-COEFFICIENTS.md).
We do not claim a new diagonal-representation theorem or research
priority. The named primary literature and exact/generalized searches
were checked on 2026-11-30 UTC; direct Google retrieval was unavailable.

## Bound the derivative order using the resultant

Let R(x)=Res_y(P,P_y), nonzero by the square-free condition.
The Sylvester matrix has at most 2D−1 rows, with entries of
x-degree at most D, so deg R≤(2D−1)D<2D². The adjugate
Sylvester identity gives R=U P+V P_y with U,V∈Q[x,y].
Substitute y=f and use additivity of total-order valuations in
Q[[x]], an integral domain with domain associated graded ring:

```
       R(x)=V(x,f)P_y(x,f),    r:=ord_x(P_y(x,f))≤deg R.
```

The supplied jet therefore determines r and the nonzero homogeneous
degree-r polynomial L(x) at the head of P_y(x,f). It also supplies
the polynomial truncation g=f through degree r. If r is already
exposed by a smaller complete jet, no resultant computation or
higher jet is needed. Two branches sharing this jet cannot differ:
the nonsingular equation below has only one solution at its
specified origin, and the radial substitution is injective on
series (each homogeneous polynomial is translated injectively).
This proves why the jet encodes the otherwise ambiguous branch,
without requiring the executable to compute the resultant.

## Shift in direction, not in the original series

Choose c∈{0,…,r}^d with L(c)≠0. Such a grid point exists
by repeated univariate root bounds, since each individual degree
is at most r. Radialize about that direction with x=t(c+z).
This is a formal homomorphism because each x_i is divisible by t;
it does not evaluate the original formal series at x=c.

Write

```
   f(t(c+z)) = g(t(c+z)) + t^(r+1) u(t,z).
```

The polynomial E(t,z,Y)=P(t(c+z),g(t(c+z))+t^(r+1)Y)
has a common factor t^(2r+1). Indeed the constant term in Y is
P evaluated at g; Taylor expansion about f shows order at least
2r+1. The linear coefficient is t^(r+1)P_y evaluated at g,
having order 2r+1 and leading coefficient L(c+z), since
g−f has order r+1. The quadratic and higher terms have order
at least 2r+2. These formal coefficient vanishings show an exact
polynomial division, without an assumed analytic path.
The residual H=E/t^(2r+1) at t=0 is
A(z)+L(c+z)Y. Its derivative at (t,z)=(0,0) is L(c)≠0,
and u(0,0)=−A(0)/L(c) is a known rational determined
by the input polynomials and jet. Subtract this constant
from u to obtain an ordinary nonsingular scalar branch v.
All polynomial expansion, grid search, and normalization
cost a parameter factor times a polynomial in input bit size.

## Recover a single arbitrary coefficient

Let N=|b|_1. If N lies in the jet, the result is already given.
Otherwise the top z-degree of [t^N]f(t(c+z)) is its original
degree-N homogeneous polynomial: replacing x by c+z leaves the
degree-N part unchanged, because every use of a constant lowers
total degree. In particular extracting z^b of degree N from this
translated homogeneous polynomial requires no interpolation
over N^(d−1) directions and no computation of other coefficients.
The exact target is [t^(N−r−1) z^b]v(t,z); the subtracted
constant cannot contribute because N>r≥0. Lean verifies the
top-degree index uniqueness and the radial exponent inequalities.

For completeness a scalar Furstenberg formula uses one rational
coefficient even for the intermediate step. Let K(X,Y) be the
rescaled equation after shifting u's origin, X=(t,z), with
K(0,0)=0 and K_Y(0,0)≠0. With X′ an independent copy of X, set

```
      F(X′,w) = w² K_Y(w X′,w) / K(w X′,w).
```

Cancel a common factor w. The denominator is then a polynomial
with nonzero constant K_Y(0,0). To see the identity, before the
substitution factor K(X,w)=(w−v(X)) W(X,w) over formal series,
where W(0,0)≠0, and expand w² K_Y/K as
w²/(w−v)+w²W_Y/W. The Laurent constant term in w of the first
is v and of the second is zero, all coefficients well-defined by
the positive X-order of v. After substituting X=w X′, extraction of
X′^a w^|a| makes exactly this old constant term. For
a=(N−r−1,b), both dimension and denominator degree are bounded
in d,D and the new index mass is O(N). Apply the rational
coefficient theorem to F, for the claimed bit time.

## Verification

[The Python implementation](singular-algebraic.py) directly constructs
the shifted chart and the scalar rational lift. Its independent closed
form oracle checks 80 targets on both signed square-root branches in two
variables, including nonzero origin corrections. An order-three collision
passes literal Wilson and signed CRT; a separate singular fixture invokes
the actual rational transport. Replay with `bash verify-singular-algebraic.sh`.
[Lean](RadialBranchArithmetic.lean) verifies the high-order stripping
inequality and exact target-index lemmas, not the resultant, Hensel or
full running-time theorem. No claim is made about choosing a branch
without a jet or arbitrary singular multi-equation systems.
