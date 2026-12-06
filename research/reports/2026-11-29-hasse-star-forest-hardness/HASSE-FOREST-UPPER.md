# An FPT Turing upper bound from a supplied Hasse feedback set

For an explicit finite poset P with a supplied set of K vertices
whose deletion leaves an undirected forest in its Hasse graph,
exact linear-extension counting is FPT Turing reducible to
#WeightedCircuitSat, the standard #W[P] oracle (see [Creignou and Vollmer](https://www.cs.ox.ac.uk/files/4803/VollmerCreignouSAT12.pdf)). Together with
the [star-modulator lower bound](README.md), this puts the
general feedback-set problem between #W[1] and #W[P] in that
oracle-reduction sense. It does not give direct parsimonious
membership, a #W[1] upper bound for the general class, or an FPT
upper bound without a counting oracle.

## Conditional polynomial on an ordered anchor simplex

Write n for the number of labels. Enumerate the at most K!
linear orders of the supplied anchor set that respect the
induced order. For each such order name the coordinates
X_1<...<X_K and set X_0=0, X_(K+1)=1. Each of the K+1 intervals
between consecutive X values is a piece. The endpoints of
allowed positions of an outside label are the latest incoming
anchor and earliest outgoing anchor in the chosen order, if
present, and 0 or 1 otherwise. Use just Hasse relations: enforcing
their generators enforces every transitive constraint.

Root every undirected residual tree arbitrarily, preserving
the poset direction of each edge. In each piece h, the
univariate position polynomial f_(v,h)(z) for an outside
vertex v is the product of its children's messages, times
0 or 1 according as that piece is allowed for v. Let B_(v,h)
be its zero-constant primitive. If v is below its parent in the
poset, the message on parent position z in piece h is

    sum_(i<h) [B_(v,i)(X_(i+1)) − B_(v,i)(X_i)]
        + B_(v,h)(z) − B_(v,h)(X_h).

If v is above its parent, use the complementary suffix from z
to 1. At a root use the total integral over all pieces and
multiply the scalars for the independent residual trees.
This recovers the exact volume conditioned on anchors.

These operations are polynomial identities on the ordered
real simplex. The degree of each message (including the anchor
coordinates) is at most its subtree size: the child products
add degrees, the primitive adds one and endpoint substitution
does not increase degree. Consequently the conditioned
volume is a polynomial of total degree at most n−K.
Every coefficient is in the ring obtained from integers by
inverting divisors of n!, since all primitive denominators
are at most n.

Given any field assignment to X at prime p>n, the same
recurrences evaluate this polynomial using only the K+1
ordinary univariate pieces at each vertex. The index of a piece
and its allow/disallow status are fixed by the *chosen symbolic
anchor order*, never by comparing field values. The assigned
field values can coincide or have any numeric order. Evaluation
commutes with formal primitives and endpoint substitutions;
there is no division by a difference between assigned anchors.
A direct bottom-up implementation takes polynomially many
field operations, with a fixed exponent in n (for instance a
coarse O((K+1)n³) bound for the pieces).

## Tensor quadrature and weighted circuit counting

On the ordered real simplex make the ratio substitution
X_i=product_(j≥i) u_j with each u_j in [0,1]. Its Jacobian is
product_t u_t^(t−1). In each variable the transformed integrand
therefore has degree at most (n−K)+(K−1)=n−1. Choose the n
distinct field nodes 0,1,...,n−1 modulo p. Apply the ordinary
linear functional x^d ↦ 1/(d+1) to each Lagrange basis
polynomial to obtain its quadrature weight. Multivariate
Lagrange interpolation and linearity give exact tensor-product
quadrature, which is also the reduction modulo p of
integration over the real cube. The total residue for the
chosen order is a sum over all K chosen node labels of
their weight product, the Jacobian value and the conditional
polynomial evaluation.

Do not enumerate these n^K summands in the FPT reduction.
For a fixed p and anchor order construct a Boolean counting
circuit with a one-hot choice block for each of the K node
labels and one additional block of length p for a residue
copy. From the selected node labels compute the contribution
as its representative c in [0,p−1], using the polynomial-time
field evaluation above. The circuit accepts exactly one choice
per block and only copy labels in [0,c). Counting satisfying
assignments of Hamming weight K+1 has exactly c witnesses
for that tuple. This is a #WeightedCircuitSat query with
parameter K+1 and explicit FPT-sized Boolean circuit: modular
arithmetic, polynomial-array operations and weight lookups
are polynomial-time deterministic operations at fixed p.
The additional circuit gates are computed, not extra guessed
inputs.

Sum the query counts modulo p over all compatible anchor orders
and multiply by n!. The [order-polytope volume
identity](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf) gives
e(P) modulo p. As in the
[interval-star membership proof](INTERVAL-STAR-MEMBERSHIP.md),
use polynomially many primes above n with product >n! and
recover the exact integer by CRT. For small n compute directly.
The exact replay tests 100 modular quadratures, including
44 with multiple anchors, against an independent labeled-ideal
counter. Its explicit quadrature loop is a reference check,
not the FPT algorithm; the counting circuit accounts for that
sum in the reduction. The entire symbolic forest recurrence
and Boolean-circuit compilation are not formalized in Lean.

Lean's `FiniteFieldQuadrature.lean` verifies the univariate finite-field
quadrature rule and the corresponding exact tensor rule for actual
multivariate polynomials with individual exponent bounds.
