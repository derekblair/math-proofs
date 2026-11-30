# Certified square-root characteristic fast path for lifted coefficient fibres

**Written result.** There is a deterministic, automatically
checkable fast path for a selected coefficient of E^(p−1)
over F_p. At fixed support configuration and fixed moment depth,
if each repeated-column row pencil that remains after isolating
its exact exceptional indices has a common denominator
polynomial **not identically zero modulo p**, it evaluates the
lifted normalized fibre in Õ_A(√p) bit operations. The
exception indices themselves may have p-divisible rational
denominators. If the certificate fails, the unconditional
[soft-linear characteristic algorithm](ONE-POINT-COEFFICIENTS.md)
still applies. This is not an unconditional square-root bound
for arbitrary multivariate algebraic series.

Classical polynomial matrix factorial algorithms are due to
[Bostan, Gaudry and Schost](https://doi.org/10.1137/S0097539704443793)
and earlier work. The contribution here is a checkable bridge
from the multivariate saturated fibre to those one-dimensional
products, including finite bad indices and p-adic denominator
loss. The separate
[univariate algebraic coefficient algorithm](https://arxiv.org/abs/1806.06543)
already achieves soft-square-root dependence without this
certificate. No universal or priority claim is made.

## Compress the parameter path before doing any linear algebra

For a lifted configuration (a,1), every saturation column has
positive integral last height. A target at height p−1 therefore
has a column path of length at most p−1. Use the saturation
cone/lattice construction to obtain its **multiplicities**, not
a list repeating columns. A conic basis gives integer parts and
one bounded remainder; replace the latter with its fixed
decomposition into the compact saturated generators.
Put all copies of a given column consecutively. There are
only parameter-many blocks and every partial sum is reachable.

Choose integer weights congruent to the targets modulo p,
for instance the single large but logarithmic-bit specialization
from the one-point proof (the prototype also tests direct weights).
For a block of column a starting at margin beta0, the step
parameter is beta0+Xa, where X runs through 1,…,L.
Fix a moment depth. In the forcing equations substitute X as
an indeterminate and work over Q(X). The coefficient equations
are affine in X. Since all matrix sizes depend only on A and
depth, symbolic elimination takes bit time polynomial in
log p and outputs bounded-degree coefficient polynomials with
O_A(log p)-bit coefficients.

If all carried coordinates are forced generically, express them
as linear functionals on the previous moment vector. Record
every nonzero pivot numerator to witness validity under
specialization. Clear common denominators across the matrix to
write the resulting map N(X)/D(X), with integer polynomial
entries in N and a single nonzero integer polynomial D.
Divide any integer content common to **both** numerator matrix
and denominator. When an evaluation would zero a recorded pivot
or D, do not use the symbolic representation there.
Instead compute an independently forced numeric row map at that
exact index. Its denominator is also O_A(log p) bits. A depth
with a generic or exact unforced read cannot accept the fast path.

There are at most parameter-many exact exceptional indices.
They can be found without scanning the block. For a fixed
polynomial F, recursively partition the integers in the interval
by the sign of F(X+1)−F(X), whose degree is lower. On a sign-constant
range for this finite difference, F is monotone on the expanded
integer range. Two binary searches locate its negative, zero and
positive pieces. Start with constant polynomials and combine
adjacent ranges. The degree is fixed, so the whole test costs
parameter times a polynomial in log p.

## Bound loss before doing matrix products modulo p^q

On nonexceptional indices require that at least one coefficient
of D is a p-unit. A nonzero polynomial modulo p has at most
deg D residue roots. Because L<p, at most deg D of the visited
indices can have D(j) divisible by p. Each nonzero integer
D(j) has O_A(log p) bits, so its valuation is O_A(1).
The valuations of independently computed exceptional denominators
fit the same bound, and there are parameter-many of them.
One can bound their sum V without finding any modular roots:
use deg D times the base-p logarithm of
Σ_i |D_i| L^i for the bulk, and compute the exceptional
valuations exactly from their small integers. If D has prime
content on a nonempty bulk interval the current certificate is
rejected entirely.

Compute the numerator matrices and denominator products
at precision p^(V+1), without any division by the individual
D(j) modulo p. The final exact fibre is p-integral by its
height, and the final denominator has valuation v≤V.
From the two residues modulo p^(V+1), deflate both by p^v
as integers, and then divide the resulting denominator unit
modulo p. This recovers the fibre exactly. Isolated modular
nonunits are deliberately not discarded. Only structural
prime content in a block disables the certificate.

## Ordered matrix factorial over a residue ring with zero divisors

For one polynomial matrix N on a nonexceptional contiguous
subinterval of length L, let b=floor(√L). Form the
polynomial matrix
N(X+b−1)⋯N(X) by a balanced product. Its degree is O_A(b).
Evaluate it at the first index of each block of length b
by a product and remainder tree using monic linear
polynomials. Reversed-series Newton division only inverts
a constant of one, so the procedure works over Z/p^(V+1)
even if a giant-step difference is not a unit or points
coincide modulo the modulus. Multiply the giant-step matrices
in the correct order, and handle the remaining fewer than b
steps directly. Apply the same method to the scalar denominator.
There are parameter-many subintervals and O_A(√p) ring
operations up to logarithms, with O_A(log p)-bit entries.
The arithmetic uses fast integer multiplication, product-tree
polynomial multiplication and monic division; the Python
prototype tests exactness, not timings. This proves the
accepted bound without charging away linear-length path
materialization or a linear scan for poles.

## Reproduction and scope

The [matrix factorial](matrix-factorial.py) matches 198 ordered
products in prime-power rings (including repeated modular
evaluation points), and six factorial-scale tests.
The [symbolic row pencils](row-polynomial-pencils.py) replay
287 exact sign partitions, eight forced numeric instantiations
and four isolated exact exceptions. The end-to-end
[stable fibre](stable-fast-fibre.py) compares six actual
accepted fibres, including a bivariate case and a case whose
expanded denominator loses two full factors of p. The code
exposes an exact fallback when it cannot certify a fast path.
[Lean](StablePrecision.lean) verifies stripping p-adic precision
and exact denominator clearing. It does not formalize the
whole pencil solver or bit complexity. Run
`bash verify-stable-fast-fibre.sh` with pinned Lean/mathlib.

The unresolved issue for a universal sublinear bound is not
the polynomial matrix factorial algorithm. It is whether
one can always choose uniformly bounded moment maps and
specializations with good enough **denominator content**, or
obtain a different p-adically stable state representation.
This proof must not be used to assume that property.
