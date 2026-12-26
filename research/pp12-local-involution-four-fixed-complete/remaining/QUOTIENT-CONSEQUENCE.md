# A type-preserving automorphism that fixes a row

Once the local exclusions in this series are combined, every derived
K12 factorization has automorphism group trivial or of order two, and a
nonidentity element must be fixed-point-free on its twelve vertices.
The latter uses the earlier support bound (at most four fixed vertices),
the separate exclusion of two fixed vertices, and all six four-fixed
pack exclusions. No claim is made about eliminating all local
fixed-point-free involutions.

Let Q be an unsigned order-12 elation semibiplane and let h be a
nonidentity type-preserving automorphism that fixes a row r. Its action
on the twelve neighboring columns preserves the derived factorization.
This action of the row stabilizer is faithful: an element fixing all
twelve neighboring columns fixes every outside-class row by its unique
root-column pair, then every nonroot column by its distinct nonempty
edge 2-factor within its preserved column class, and then every anchor
by choosing a fixed nonroot column which meets it. The class
preservation used here is intrinsic: distinct same-class rows (or
columns) are exactly the pairs with zero common incidences.

It follows that h is an involution and has no fixed column class:
each column class has exactly one column incident to r, which would
have to be fixed if its class were invariant. In particular h has
no fixed column either. Its six transposition edges on the derived
K12 are exactly the fixed unordered pairs, hence it fixes exactly six
outside-class rows. It fixes an even, positive number of members of
r's six-member class. Thus the total number of fixed rows is 8, 10,
or 12.

For completeness, this is also the number of fixed row classes.
View the incidence matrix A as a real linear map from the column
permutation representation to the row representation. It intertwines
h. The subspaces of coordinates constant within each class are
preserved by h in both representations, as are their orthogonal
complements. The permutation blocks ensure A carries the complements
to one another, and its Gram matrix is
AᵀA=12I+2J−2 diag(J_6,…,J_6). Hence AᵀA=12I on the column complement,
so A gives an isomorphism of the two 60-dimensional complementary
representations. Taking traces gives
fix_rows(h)−fix_row_classes(h) = fix_columns(h)−fix_column_classes(h).
The right side here is zero, proving the assertion.

Dually a nonidentity automorphism fixing a column has no fixed row or
row class and fixes 8, 10 or 12 columns and column classes. These
consequences need no choice of signing. In particular the no-common
fixed row and column conclusion is only about type-preserving
quotient automorphisms; it is not a statement about polarities or
the existence of any projective plane.
