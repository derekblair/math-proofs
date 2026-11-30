# Square-root coefficient extraction from a finite toric symbol certificate

> **Prior-art update:** [Harvey's deformation recurrence](HARVEY-PRIOR-ART.md) gives an unconditional soft-square-root dependence on the prime for bounded-degree powers of exponent O(p). The algorithm described below is an alternative, not the strongest known prime-exponent comparison.

**Written theorem.** For a fixed lifted monomial support A=(a,1),
a selected coefficient of E^(p−1) over F_p can be computed
deterministically in Õ_A(√p) bit time when the finite symbol-rank
check below passes at the actual weights and the prime exceeds the
fixed primitive facet heights. No rational-pivot denominator-content
assumption remains on this class. Modulo-p resonances at isolated
steps along the physical path are handled at fixed p-adic precision.
If the symbol check fails, the unconditional
[soft-linear prime algorithm](ONE-POINT-COEFFICIENTS.md) remains
available. This does not claim the square-root bound for degenerate
polynomials or for all scalar algebraic input.

The [previous certified fast path](STABLE-FAST-FIBRE.md) checked
the denominator content of each symbolic row-pencil output.
Here we derive a sufficient certificate directly from the fixed
Newton support and the given weights, by separating the symbol
reduction from an explicit facet-based shift inversion. This is
compatible with classical facet descriptions for normal GKZ
contiguity, for example
[Saito's b-function methods](https://da.lib.kobe-u.ac.jp/da/kernel/0100499849/0100499849%28scanned%29.pdf).
The proof below is stated directly on the finite factorial
moment polynomial. It does not assume a positive-characteristic
holonomicity theorem or priority.

## Lattice, height and finite symbol certificate

Use the saturation of the original nonnegative configuration in
its column lattice L. Write S=cone(A)∩L and use the semigroup ring
with basis monomials t^g for g∈S. Projection onto independent rows
is injective on the real span, so calculations can use these rows
along with the induced height and facet functions. Every saturating
column has positive integral height. Give all added columns weight
zero; only original height-one columns can have nonzero weights.

Over the integer lifts of the input weights, define the graded
symbols f_i=Σ_j a_ij w_j t^(a_j), with f_i in height one. For
a fixed candidate D, store all moment coordinates U(g) with height
at most D, including g=0. At each height h>D through D+H test that

```
        { t^u f_i : height(u)=h−1 }
```

spans the entire height-h component of the semigroup ring over F_p.
Here H is the maximum over any shift column a of
Σ_F F(a), with F ranging over the primitive integral supporting
functions of cone facets (primitive on L). All tested vector spaces
and H are parameter-bounded for fixed A,D. If the test passes, choose
basis rows by elimination modulo p and invert the same square matrix
over Q with the integer lifts. Its determinant is a p-unit.

Thus each monomial in the tested heights is a linear combination
of t^u f_i with p-integral coefficients, and the Euler identities give

```
          U_beta(t^u f_i) = (beta_i−u_i) U_beta(u).
```

Reduce supplied higher moments to the stored window by applying these
height-one decreases. The coefficients of this reduction are polynomial
in beta with p-unit constant denominators. The stated algorithm only
needs this finite rank check; no decision about all heights or
asymptotic nondegeneracy is made by the executable. In the familiar
case where the logarithmic symbols have finite-codimension ideal,
such a window exists. The zero-dimensionality condition is often
verified by ruling out common logarithmic-gradient zeros on each
nonzero face torus, but the theorem needs only the actual finite ranks.

## Invert a monomial shift by decreasing a facet deficit

Consider a transition from beta−a to beta along column a, with
both margins on the positive monomial path. If g−a∈S, then by
formal differentiation of the defining factorial sums
(U_beta(g)=U_(beta−a)(g−a)), known after reduction to
the old moment window.

Otherwise g−a∈L but is outside the cone. Pick a violated facet
F, so F(g)<F(a). The F-linear combination of Euler identities
reads

```
  (F(beta)−F(g)) U_beta(g)
      = Σ_j F(a_j) w_j U_beta(g+a_j).
```

There is no exact division by zero: F(beta)≥F(a)>F(g)
for a positive path step. Each summand with nonzero scalar
coefficient raises F(g) by a positive integer and does not
decrease the score on any other facet. Therefore the nonnegative
integer deficit

```
               Σ_F max(0,F(a)−F(g))
```

strictly decreases on every recursive call. It starts at most H,
so all calls enter a+S after at most H steps unless all coefficients
already vanish. Nonzero-weight columns used at an inverse step
have height one, hence no queried monomial has height above D+H.
At an entering monomial, apply the old-degree reduction just
proved. These two finite recursions compute the entire step map
on the carried moments explicitly, without generic row forcing
at the actual weights and without materializing the whole path.

## Why the polynomial denominators pass the earlier fast-path test

Store the path by multiplicities, grouping equal shift columns.
In a group beta=beta0+X a. Every nonconstant denominator
of the inverse recurrence is a factor of the form

```
                 F(beta0) + X F(a) − l,    0≤l<F(a).
```

Its leading coefficient is F(a)>0. If p exceeds the fixed
facet heights, that leading coefficient is a unit.
Other denominators arise from the p-unit constant symbol
matrix inverses. Therefore a common clearing denominator can
be chosen with nonzero reduction mod p: simply use products
of these linear factors and p-unit constants. There is no reliance
on cancellation in the computed state. Normalization of the
exact rational step matrix cannot introduce a prime-content
obstruction where such a representation exists.

All physical indices have positive rational denominators.
Each factor may vanish mod p at an isolated residue; a path
has length less than p by its final height. Thus only
parameter-many occurrences have positive p-adic valuation,
and their total valuation is bounded independently of p.
The [ordered matrix factorial and precision deflation](STABLE-FAST-FIBRE.md)
therefore give Õ_A(√p) bit time per selected fibre using fixed
D and fast integer arithmetic, including logarithmic-bit
input preprocessing. Apply Wilson's factor −1 to the output
to get the corresponding coefficient of E^(p−1).
If every selected power coefficient of a Cartier computation
uses this same accepted symbol window, the same bound applies
per base-p digit in that computation (up to the degree/dimension
factor). Changing prime or weights requires rechecking the certificate.

## Exact reproduction

[facet-transport.py](facet-transport.py) constructs primitive facets,
a compact normalized column set, the symbol reductions, and the
explicit inverse maps. It checks 44 exact selected fibres,
including bivariate and nonnormal-support cases, with 13 accepted
examples having nonzero p-adic denominator valuation. It rejects
three repeated-root symbol windows rather than silently spending
linear time or issuing a wrong result.
[FacetDeficit.lean](FacetDeficit.lean) verifies the strict decrease
and positivity of each inverse denominator; the entire algorithm
and geometric certificate are written only.
Replay with `bash verify-facet-transport.sh`.
