# Type 1 ruled out: two regular 4-orbits and two equal-kernel 2-orbits

This excludes the type-1 action of an elementary abelian group
G≅C2² on any derived K12 one-factorization of an order-12 elation
semibiplane: two regular 4-vertex orbits and two 2-vertex orbits
with the same line kernel. The prior rank-two census, the separate
type-5 result, and this packet leave just the action with three
regular 4-orbits. That remaining type is not searched here.
General rank-two symmetry, arbitrary elation semibiplanes, and
order-12 projective-plane existence remain unresolved.

## Exact normalizer and free-cover restriction

Previous unsigned local exclusions bound the vertex automorphism
group of a root one-factorization by 4. In the presence of a marked
G of order four, the full group must equal G. Therefore the
stabilizer of a viable one-factorization in N(G)/G must be trivial.
A nontrivial stabilizer is a relabeling of the one-factorization
outside G, which is forbidden by that bound. This uses no action
on any chosen rooted partitions, nor any extension to a quotient
automorphism or collineation.

Use two-bit elements of F2². The first regular orbit is 0–3;
the second is 4–7. Translations in G act on these by XOR in
each orbit's local coordinates. On each of the pairs 8–9 and
10–11 the action uses only the high bit (both have line kernel
span(1)). A normalizing map induces a linear automorphism of G
preserving the kernel line, which is either identity or the shear
s(x,y)=(x+y,y). It can interchange the two regular orbits and,
independently, the two size-two orbits. For each orbit the image
of a base point can be chosen freely in the target orbit, giving
|N(G)|=2·2·2·4²·2²=512. Common translation in G lets one choose
the target of the first regular orbit's zero to have local
coordinate zero, so N(G)/G has 128 representatives. The exact
catalog action on eligible matching-orbit IDs has 128 distinct
permutations, verified both in the primary generator and in the
independent explicit coordinate model. Lean checks the finite
coordinate model (128 distinct maps and all translation
conjugation identities).

## Exact 2,199-member free census

Enumerate all perfect matchings by pairing the least unused vertex
with each available mate. An orbit under G is eligible precisely
when the constituent matchings are pairwise edge-disjoint. Their
union contains entire graph-edge orbits. A full invariant
one-factorization is exactly a disjoint exact cover of K12 by
such eligible matching orbits.

One program works in the 22 graph edge-orbit coordinates.
It enumerates matching-orbit exact covers by branching on an
uncovered edge orbit, retains one canonical cover per normalizer
orbit, and checks the normalizer stabilizer. The independent
program instead regenerates the 327 eligible matching orbits
in 66 physical edge coordinates, branches on a different edge
order, and counts every labeled cover by its stabilizer size
without canonicalizing. It independently checks that the
submitted free representatives are valid with pairwise-disjoint
normalizer orbits of size 128. Their union size equals the
independently counted number of free labeled covers.

| Stabilizer order in N(G)/G | Labeled covers | Marked orbits |
|---:|---:|---:|
| 1 | 281472 | 2199 |
| 2 | 119808 | 1872 |
| 4 | 8768 | 274 |
| 8 | 64 | 4 |
| Total | 410112 | 4349 |

Distinct marked orbits need not be distinct among all unmarked
one-factorizations. All 2,199 free marked representatives are
checked for unsigned compatibility; all others are impossible
under the earlier local automorphism bound.

## All free covers fail the rooted unsigned test

The unsigned elation quotient is a 12×12 arrangement of 6×6
permutation blocks as in
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
Fix a root row; the 12 root columns, one per class, are K12
vertices. Rows outside the root's class identify with unordered
pairs of root columns. Each outside row class gives a perfect
matching, an edge colour. Each nonroot column in class j meets
one other row in the root row's class (its anchor), and its
outside-class incidences form a rainbow 2-factor on K12−j.
Every degree is two, from meeting each other root column
in two rows, and the permutation blocks give one edge per
colour. The five factors partition K12−j. Distinct-class
nonroot columns meet in two rows, one of which is a common
anchor when their anchors coincide. Consequently any two
deleted-class partitions have a 5×5 intersection table whose
rows and columns each permute (1,2,2,2,2).

Enumerate each domain exactly, taking one edge of every colour
outside the deleted vertex with degrees at most two. The eleven
edges force every remaining degree to be precisely two. Branch
on the unique selected factor through an uncovered edge to list
all partitions. Domain cardinalities are equal throughout a
G-vertex orbit because relabeling gives a bijection of domains
(not a requirement on the chosen partitions). The domain sizes
therefore need only be compared at 0,4,8,10. Both vertices in
the first comparison are chosen from the smallest such orbit
domain (ties in order 0,4,8,10); take its first two vertices.
Every orbit has at least two vertices, so this pair minimizes
the first Cartesian product among all choices. If that orbit
is regular, take its third vertex for the triangle test; if it
has size two, take the representative of the lowest remaining
domain. All choices of partitions are still tested independently.
In both implementations all used domains are generated directly,
without a symmetry assumption on partition selections.

Of the 2,199 free representatives, 318 already have an empty
domain. The minimizing choice requires 105,446,239 first-pair
tests, compared to 239,746,766 for a fixed pair (0,1), without
any circuit-level shortcuts. There are 1,154 admissible first
links, and just two two-step paths (zero-based rows 250 with
deleted vertices 4,5,6 and 287 with vertices 8,9,0). Neither
passes the final pair test. The independent programs use
different edge coordinates and branch ordering. They agree on
all the per-candidate domain sizes, choices, and overlap counts.

Run the source using Python 3, a C++17 compiler and Lean 4.
Set TMPDIR to an isolated workspace directory. The incidence
proof and exhaustive scans are not formalized in Lean; the
finite normalizer model arithmetic is kernel-checked.
