# Size bound for the type-preserving automorphisms of a liftable order-12 quotient

Let Q be the unsigned elation semibiplane of a hypothetical order-12 plane
with its involution, and let Γ = Aut⁺(Q) preserve the row and column types.
Assume the previously proved facts that Γ is a 2-group for a liftable Q
and that every derived K12 one-factorization in Q has automorphism group
of order at most 4.

Fix any row r. Its twelve neighbor columns form the vertex set of the
derived K12; each other-class row is uniquely specified by the two root
columns it meets, and each other row class specifies a perfect matching.
Hence Γ_r acts on this vertex set preserving the one-factorization.
Here both row and column classes are intrinsic: two distinct members have
zero common incidences exactly when they are in the same class.

This action of Γ_r is faithful. An element fixing all twelve root
columns fixes each column class and, by uniqueness of its pair of root
columns, every other-class row. Any nonroot column of class j is then
fixed: its incident other-class rows form its rainbow 2-factor in
K12−j, and the five factors in that class partition the edge set and
are nonempty and therefore distinct. Finally each other member of r's
row class meets some fixed nonroot column. Such a column meets r's row
class in exactly one row (the permutation block condition), and the
class is preserved by the automorphism fixing r. Thus that member is
fixed too. This accounts for all rows and columns, proving faithfulness.

Consequently every row stabilizer in Γ has order 1, 2 or 4. Since Γ is a
2-group, if |Γ|≥4 every orbit size in the action on the 72 rows is a
multiple of |Γ|/4. Their sum 72 is also such a multiple. As v₂(72)=3,
we get |Γ|/4≤8, i.e. |Γ|≤32. The case |Γ|<4 is immediate.

The 2-group premise uses the free action on the nonempty affine set
of admissible lift-signing classes and the bound on the collineation
group of a projective plane of order 12; the assertion is thus only
about liftable order-12 quotients and type-preserving automorphisms.
It neither bounds polarities nor says arbitrary unsigned semibiplanes
must be liftable.
