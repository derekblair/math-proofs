# Local rooted constraints and duality of the unsigned model

Use the [unsigned elation semibiplane of Moorhouse, section 2](https://ericmoorhouse.org/pub/planes.pdf).
Its order-12 incidence matrix A has 12-by-12 blocks of 6-by-6
permutation matrices. Two rows within one class are disjoint;
two from different classes share exactly two columns.

## The transpose satisfies the same conditions

For both row and column coordinate spaces, split over the reals
into the space U of vectors constant within each block of six,
and its orthogonal complement V of vectors summing to zero
within each block. Each permutation block preserves constant
vectors and zero sums. Hence A and its transpose map the
corresponding subspaces to one another. On the row V, the known
row Gram matrix AAᵀ is 12I: diagonal blocks are 12I and all
off-diagonal blocks are 2J, which kill zero-sum vectors. Since
the two V spaces have the same dimension, the restriction of A
is invertible there and AᵀA is 12I on column V. On column U,
write the constants in the 12 classes as c₁,…,c₁₂. The vector
A c is constant with value Σcⱼ in every position, and AᵀA c is
constant with value 12Σcⱼ. These are exactly the actions of a
matrix with diagonal blocks 12I and off-diagonal blocks 2J.
Therefore the column Gram matrix has that form. In particular
the transpose is also an unsigned elation semibiplane.

## Local one-factorization and quartet condition

Fix a root row r. Its twelve incident columns are the vertices
of K12, one from each column class. Each of the 66 rows outside
the class of r is incident to exactly two of these columns and
gives their edge. Any two of the twelve root columns have exactly
two common rows, one r and one outside its class, so every edge
occurs exactly once. Each other row class gives a perfect matching:
the six rows match the twelve vertex columns by the permutation
block property. These eleven colors therefore partition K12.

Fix a root column c (one of the twelve vertices) and delete its
vertex. Each of the five other columns in its column class is
disjoint from c and gives a 2-regular spanning graph on the other
eleven vertices, because it meets each of their columns at two
rows. All those rows are outside the class of r: the unique
root-class row on this other column is different from r and
hence cannot meet any root column. Each graph uses one edge per
matching color by the block property. The five graphs partition
the edges of this K11, since rows not incident to c meet one
column in that class.

Consider two different deleted vertices and two resulting factors,
one from each. Their corresponding columns meet in exactly two
rows. Exactly one of these is in the class of r when their
root-class anchor rows are equal, and zero are there otherwise.
Thus the outside overlap is one for equal anchors and two otherwise.
Both lists enumerate the same five possible anchors bijectively.
The numerical overlaps must therefore have precisely one 1 per
row and column, and 2 everywhere else. Forgetting anchor names is
a necessary relaxation. Taking four roots imposes six such pair
conditions. A zero answer from the exact quartet test is an
obstruction to realizing that local one-factorization.

## Faithfulness of a root stabilizer

An incidence automorphism fixing r permutes the twelve root columns
and their one-factorization colors. If it fixes all twelve columns,
every outside row is fixed, because its root pair determines it.
A nonroot column is determined by its eleven outside rows, since
distinct columns share at most two rows. Finally the five other
rows in the root class are fixed, since they are uniquely indexed
by their incident column in any one preserved column class.
Thus a row stabilizer acts faithfully on the local vertex
factorization. Applying the same proof to the transpose gives
faithfulness for column stabilizers as well.
