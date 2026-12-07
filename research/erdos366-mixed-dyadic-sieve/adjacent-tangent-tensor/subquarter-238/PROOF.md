# Anisotropic recovery on the cubefull gap slice

This changes the *recovery* step in the
[constructive subquarter algorithm](../subquarter-proof/PROOF.md),
not the production of the real auxiliary. It proves the mixed-curve
bound below for all three class pairs, matching the bit model and
fixed nonzero signed gap in the preceding algorithm. The linear and
axis cases and modular alternatives are unchanged. The result is a
mathematical algorithm and exact dispatcher, not an integrated
benchmark, a search result for adjacent cubefull integers, or Lean
formalization. No literature priority is claimed.

## Weighted determinant on the affine gap slice

After reducing the two rational-ratio lattices, let the coordinate
bound exponents in the two primitive pairs be
\((L,S)\) and \((T,U)\), with \(L\ge S\) and \(T\ge U\).
If a shorter bound is below one, that integer coordinate is zero;
the primitive pair then has at most two possibilities and the other
ratio can be recovered directly on the fixed-gap equation. Otherwise
the exponents can be taken nonnegative and with
\(L+S\le a-h+o(1)\), \(T+U\le g-h+o(1)\) as in the
preceding rank-two rectangle bounds. Here \(a,g\) are the two
variable class totals and \(N^h\) is the number of real intervals,
up to \(N^{o(1)}\).

Take one absolutely irreducible auxiliary component \(G\) of
bidegree \((\alpha,\beta)\), both at least two, and let \(F\)
be the original gap form of bidegree \((p,q)\) in the reduced
coordinates. If \(G\mid F\), this component has no point in a nonzero
gap slice. Otherwise their intersection scheme \(Z\) in
\(\mathbb{P}^1\times\mathbb{P}^1\) has length
\(d=q\alpha+p\beta\). Over \(\mathbb{Q}\), stratify it by which
of the two *short coordinates* vanish. Write \(d_{00},d_{10},
d_{01},d_{11}\) for these lengths, including scheme multiplicities.

For every large enough fixed integer \(k\), the degree \((pk,qk)\)
sections restricted to \(G\), modulo \(F\) times sections of degree
\((p(k-1),q(k-1))\), identify with the restrictions to \(Z\).
This is the exact sequence for the Cartier divisor cut out by \(F\)
on \(G\) and vanishing of the \(H^1\) term for large \(k\).
For specificity, the defining sequence of the bidegree
\((\alpha,\beta)\) curve on \(\mathbb{P}^1\times\mathbb{P}^1\)
gives that vanishing once both degrees of the relevant twists are
nonnegative. The bounds depend only on the fixed degrees.

At level \(k\), choose a monomial basis of this quotient as follows.
Given a choice of anchor coordinate on each \(\mathbb{P}^1\),
take sections consisting of the two anchors raised to \(pk-M\)
and \(qk-M\), times every monomial of bidegree \((M,M)\).
For a fixed sufficiently large \(M\) (for example \(M\ge d\))
and \(k\) large enough, their restrictions vanish on the parts
of \(Z\) outside the two anchor charts: a vanishing anchor is
nilpotent on the corresponding local Artin ring of length at
most \(d\). On the patch where both anchors are nonzero, the
fixed-degree residual monomials span the full affine scheme
coordinate ring. Indeed its two affine ratios generate it,
and the span of monomials of total degree at most \(j\) strictly
increases until stabilization, so degree \(d-1\) suffices.
The nonzero common anchor factor is invertible in the patched ring
after trivializing the line bundle. Thus this list spans exactly
the patch summand. Use the four anchor pairs in order: short-short,
long-short, short-long, long-long; take independent monomials
greedily after the previous pair. The new dimensions are precisely
\(d_{00}, d_{10}, d_{01}, d_{11}\), respectively. In particular
no large-coefficient rational linear combinations are needed.

In the affine gap slice, a chosen section \(H\) at level \(k\)
corresponds to the regular coordinate function \(H/F^k\) in the
Segre–Veronese lift. Multiplying by the fixed gap to the power
\(k\) makes its value at any actual solution equal to the
integral monomial \(H\). The filtered bases, accumulated from
all levels through \(K\), are independent as coordinate functions:
in a relation, reduce the highest nonempty level modulo \(F\)
on \(G\), then descend. Each function can be expressed by
degree at most \(K\) in the lift coordinates since a monomial
of bidegree \((pk,qk)\) factors into \(k\) monomials of bidegree
\((p,q)\). All these operations are fixed-degree rational linear
algebra with polynomial bit cost.

The resulting \(r=dK+O(1)\) functions have sum of base-\(N\)
height exponents at most
\[
 \frac{K^2}{2}
 \big[d_{00}(pS+qU)+d_{10}(pL+qU)
        +d_{01}(pS+qT)+d_{11}(pL+qT)\big]+O(K).
\]
The additive error is uniform over the bounded scale exponents.
Apply the constructive smooth residue-class jet determinant from
the preceding proof to these independent regular functions.
At a good prime \(P\) the index of the jet lattice is at least
\(P^{r(r-1)/2}\), exactly as with the usual monomial space:
point evaluation in one residue class uses a single regular
parameter divisible by \(P\), and all coordinates are integral
at actual points. Normalize each coordinate by its own height
bound; the determinant is now divided by the product of those
bounds. Let \(K\) be a sufficiently large constant after fixing
the exponent slack. The good-prime scale can therefore be taken
with exponent
\[
 \frac{
 d_{00}(pS+qU)+d_{10}(pL+qU)+d_{01}(pS+qT)+d_{11}(pL+qT)}
 {d^2}+\epsilon.
\]
For explicit smooth primes, take the same finite birational integral
plane projection from the preceding proof. Compute rational inverse
functions in its two coordinates by fixed-degree elimination.
Handle the finite exceptional fibres directly. In the prime
coverage product include each nonzero inverse denominator value
at the candidate as well as its nonzero partial derivative and
the fixed gap. Their bit lengths are polynomial in the input
height, so polynomially many suitable primes still suffice.
On a selected smooth residue chart with inverse denominators units,
the H/F^k functions have ordinary integral parameter series via
implicit lifting and rational composition. Therefore the weighted
jet index and the bound on smooth residues per prime both apply.
A nonzero LLL linear combination is nonzero on this irreducible
curve by the displayed filtered independence; fixed-degree
elimination and exact primitive-pair recovery proceed as before.

## Limit the mass on the most expensive corner

For bidegree \((2,2)\) let \(D=2(p+q)=d\), which is 14, 16 or 18.
The corner where *both* short coordinates vanish is one rational
point, regardless of the two reduced bases. It has intersection
multiplicity at most 8 with \(Z\).

To see this, undo the two invertible lattice coordinate changes.
At a point in the original ratio torus, the gap-zero curve is
parametrized over an algebraic closure by the two ratios
\(\lambda t^q,\mu t^{-p}\), with nonzero constants. Substitution
into a bidegree \((2,2)\) polynomial gives a Laurent polynomial
with at most nine distinct powers: if
\(qi-pj=qi'-pj'\) with \(0\le i,j,i',j'\le2\), then
coprimality and \(p,q\ge3\) force both coordinates equal.
At any nonzero parameter value, no nonzero combination of nine
distinct powers can vanish to order nine: the derivative operators
\((t\,d/dt)^j\) give a Vandermonde matrix after nonzero diagonal
scaling. The gap-zero curve is smooth there. If only one original
ratio is 0 or infinity, or both ratios approach the same extreme,
the point is not on the gap-zero curve. At an opposite extreme
corner the branch has local parameter giving the two appropriate
small coordinate ratios as nonzero multiples of \(t^q,t^p\).
The local exponents \(qi+pj\) again are all distinct. The
irreducible \(G\) has a nonzero term with \(i=0\) and one with
\(j=0\), since it does not contain a coordinate fibre. The
order of its restriction is thus at most \(2\min(p,q)\le8\).
The local intersection multiplicity is that order on the single
normalized branch of \(F=0\) (the branch is single by coprimality).
This proves the bound including at the cusps.

Hence at least \(D-8\) summands in the stratum count save at least
\(\min(p(L-S),q(T-U))\) relative to the most expensive height.
Since \((D-8)/D\ge3/7\) for these three values of \(D\), the
recovery exponent can use
\[
 \frac{pL+qT-\frac37\min\big(p(2L-(a-h)),q(2T-(g-h))\big)}
      {D}+\epsilon .
\]
The \(o(1)\) slack from the products is absorbed in epsilon. On
other mixed components the ordinary degree bound has
\(d\ge D+\min(p,q)\). The common conservative bound is therefore
the maximum of
\[
 \frac{pL/7+qT+(3p/7)(a-h)}D,\qquad
 \frac{pL+qT/7+(3q/7)(g-h)}D,\qquad
 \frac{pL+qT}{D+\min(p,q)} .
\]
All \(L,T\) coefficients are nonnegative. As in the earlier
rank-two tail proof, substitute the nominal exponents
\(\ell,\tau\) in the aggregate cost: the doubled moment
coefficients remain below two, so Cauchy–Schwarz and each tail
estimate apply with the same slack. The other orientation terms
\(\ell/(p+q),\tau/(p+q)\) are unchanged. Each expanded affine
piece is nondecreasing in \(h\); for the first saving term, for
example, its total coefficient including interval count is at
least \(1-(4p/7+q)/D>0\).

## Dispatcher

All three mixed forms are tested for each of the nine pairs of
chosen lattice tails; no choice of recovery component is assumed
in the cover. The geometry of the normalized real auxiliary,
the exact signed-gap scope, the nine modular branches, and the
independent positive-rational margin verifier are inherited.
## Refined recovery: bound each high-coordinate fibre separately

For a \((2,2)\) component, the length of \(Z\) along the first
short-coordinate-zero line is at most \(b_q\), and along the
second at most \(b_p\), where \(b_3=b_5=8\) and \(b_4=10\).
If the fixed original coordinate is zero or infinity, it has only
the singular endpoint just analyzed, of multiplicity at most 8.
Otherwise, normalize one preimage on the toric parameter to \(1\).
The other nonzero preimages differ by roots of unity of order
dividing \(q\) in the first case, or \(p\) in the second. At most two
can lie on \(G=0\): its restriction to the fibre is a nonzero
degree-two homogeneous polynomial. One preimage has contact at
most eight by Vandermonde. For two preimages the exact Hermite
rank check in the accompanying Python source excludes total
contact above the stated bounds. In detail, the columns are the
nine exponents \(qi+pj\), \(0\le i,j\le2\) (a flip of \(j\) and
multiplication by a monomial puts the torus Laurent exponents in
this form). The row blocks are Euler derivatives of orders
\(0,\ldots,m-1\), \(0,\ldots,n-1\) at \(1,\zeta\).
The check certifies rank nine over the cyclotomic field: each
root of unity maps to a primitive root of the same order in
\(\mathbb{F}_{1201}\); a nonsingular minor there implies a
nonzero minor over the cyclotomic field. It covers both orders
of every class pair, all nontrivial roots, including order two
for fourth roots, and all \(1\le m,n\le8\). The fixed lattice
coordinates cause no extra case because the fibres are described
after undoing the lattice maps.

The stratum-weight penalty separates across the two coordinates.
At least \(D-b_q\) of the \(D\) intersection lengths use the
first short coordinate; at least \(D-b_p\) use the second.
Set \(\gamma_x=\min(1/2,(D-b_q)/D)\) and
\(\gamma_y=\min(1/2,(D-b_p)/D)\). The worst weighted
recovery exponent for the \((2,2)\) case is therefore at most
\[
\frac{p(1-2\gamma_x)L+q(1-2\gamma_y)T+
             p\gamma_x(a-h)+q\gamma_y(g-h)}{D}+\epsilon.
\]
Again the moment coefficients are nonnegative and the expanded
exponent stays nondecreasing in \(h\): the coefficient lost from
\(h\) is at most \([p(1-\gamma_x)+q(1-\gamma_y)]/D\le1/2\).
The max with the preceding non-\((2,2)\) branch gives the
dispatcher. The rank check does not claim maximal contact
where a Hermite rank is deficient in the finite field; it only
uses full-rank cases above the displayed bounds.
## Mixed components of total bidegree at most six

The same weighted gap-slice argument applies to all profiles
\((\alpha,\beta)\) with \(\alpha,\beta\ge2\) and
\(\alpha+\beta\le6\). For these profiles the elementary
rank computations below bound the length of each projected
short-coordinate-zero fibre. Write \(d=q\alpha+p\beta\).
On any torus fibre the support is at most \(\beta\)
distinct preimages on the first projection (the restriction
of the irreducible \(G\) to the fibre is nonzero). Similarly
it is at most \(\alpha\) on the second projection.
After scaling one preimage to one, the other preimages are
selected among the \(q\)-th roots of unity for the first
projection, or the \(p\)-th roots for the second.

In the first projection, the Laurent polynomial restricted to the
parametrization has support contained in the distinct exponents
\[
 E=\{qi+pj : 0\le i\le\alpha,\ 0\le j\le\beta\}.
\]
The sign change and monomial factor used in the preceding fibre
proof explain the plus sign. A single nonzero contact has order
at most \(|E|-1\) by Vandermonde. For multiple preimages, the
published source tests the Hermite matrix for every subset of
the cyclic group containing one, and every positive distribution
of orders totaling \(B+1\), each at most \(|E|-1\). If they all
have rank \(|E|\) modulo 1201, then total order cannot exceed
\(B\) in characteristic zero. Larger orders could be truncated
to exactly \(B+1\), so no larger search is necessary. The use of
full rank retains the same cyclotomic reduction argument. The
second projection exchanges \((p,\alpha)\) and \((q,\beta)\).

At a cusp the multiplicity is at most \(\min(q\alpha,p\beta)\):
there is a term with each of \(i=0,j=0\), by irreducibility
and the absence of coordinate-fibre factors, and its smaller
possible weight is below \(pq\) in these six profiles.
The first potential collision \(qi+pj=qi'+pj'\) for distinct
indices lies at or above \(pq\), since differences must be
multiples of \(p\) and \(q\). Thus the guaranteed low term
does not cancel. This includes all non-torus fibres; smooth
preimages in the torus are handled by the Hermite rank check.

If \(b_x,b_y\) are the respective upper bounds on the fibre
lengths from this certificate, set
\(\gamma_x=\min(1/2,(d-b_x)/d)\) and
\(\gamma_y=\min(1/2,(d-b_y)/d)\).
Use the preceding refined recovery formula with \(d\) in place
of \(D=2(p+q)\). For all remaining profiles, degree
\(d\ge D+3\min(p,q)\) yields the ordinary mixed-type upper bound.
Taking the maximum over these seven possibilities is safe
regardless of what factors the real auxiliary produces.
