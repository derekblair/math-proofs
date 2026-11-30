# Order-12 elation quotients: exclude every rank-three elementary abelian local symmetry

The derived K12 one-factorization at a row of an order-12 elation
semibiplane cannot have an elementary abelian rank-three subgroup in
its vertex automorphism group. Combined with prior order 3,4,5,7,8,11
exclusions, the possible local automorphism groups are elementary
abelian of order at most four (any larger elementary abelian group
contains a rank-three subgroup). These symmetries are only of the
derived one-factorization. No extension to an unsigned partition,
a quotient automorphism or a collineation is assumed. This does not
resolve arbitrary elation semibiplanes or the plane existence problem.

## Complete permutation-action census

Let G=F2³ be such a group. A vertex orbit with kernel K is the
translation action on G/K because G is abelian and transitive on
that orbit. A vertex action is therefore specified by a multiset
of subgroup kernels, with weights |G:K| summing to 12. A nonidentity
permutation in a K12 one-factorization fixes at most four vertices
([Seah–Stinson, Lemmas 4.2–4.3 and Table 2](https://doi.org/10.1090/S0025-5718-1988-0929557-1)).
Indeed, if an involution with k transpositions has f>0 fixed
vertices, its f−1 fixed colours use only edges within the fixed
set and within the moved set. Thus f−1≤2k−1 implies k≥3. At k=3,
each of five fixed colours would consume a distinct one of only
three transposition edges, because the pairs not joined internally
must be joined two at a time. This is impossible.

For any nonzero element, the weights of the kernels containing it
are therefore at most 4 (in particular the combined action is
faithful). The program exhausts all 16 subsets of F2³ which
are subgroups, chooses each nondecreasing kernel multiset meeting
the vertex total and the seven load caps, and collapses it by all
168 basis maps of GL(3,2). There are 148 multisets before basis
normalization and exactly 10 after. The Lean replay checks all
16 masks, their quotient weights, and the unnormalized 148 count.

An independent enumeration of these actions starts with vertex
orbit sizes:
* An orbit of size 8 leaves total 4 and already forces all
  seven load caps (each nontrivial element moves that orbit).
  The rest consists of a size-4 orbit, two size-2 orbits with
  equal or distinct hyperplane kernels, one size-2 orbit and
  two singletons, or four singletons: five types.
* If there is a size-4 orbit, no singleton is allowed: the
  corresponding kernel line contains an element already fixing
  four vertices. For shape 4+4+4 all three kernel lines are
  distinct, and are either dependent or independent, two types.
  For 4+4+2+2 the lines are distinct and both hyperplanes must
  omit both lines. There are exactly two eligible hyperplanes
  (a defining covector takes value 1 on both line vectors).
  They are interchangeable by changing the third basis vector,
  giving equal or distinct, two more types. For 4+2+2+2+2 every
  hyperplane omits the kernel line and all four are distinct:
  a duplicate and any other distinct hyperplane intersect in a
  nonzero vector in at least three of the hyperplanes, fixing
  six vertices, and if all coincide the bound also fails. Thus
  there is just one type.
* With only size-1 and size-2 orbits, any singleton permits
  selecting orbits covering at least five vertices whose
  total quotient rank is at most two (use at most two pairs
  and enough singletons). Their common kernel is nontrivial.
  With no singleton, all six size-2 orbits give 36 fixed-point
  incidences across the seven nonzero elements, which cannot
  exceed 28. Thus all small-orbit shapes are excluded.

This second construction generates the same ten normalized kernel
multisets. The basis quotient changes coordinates only; it makes
no identification between choices of rooted partitions.

## Whole-group matching-orbit exact cover

For each action, enumerate all 10,395 perfect matchings by
pairing the least unmatched vertex with each other available
vertex. An invariant one-factorization is a union of entire
orbits of perfect matchings. An orbit is eligible iff its
distinct matchings have no repeated edge. Its union then
contains entire edge-orbits, so exact covers of edge-orbits
by eligible matching-orbits enumerate all invariant one-factorizations.

Normalize these completed covers by the full normalizer of the
marked group action. Such a map acts by a common linear basis
map on G, sends each quotient orbit to an orbit with the
transformed kernel, and chooses the image of its base point
freely. Every such map normalizes the marked group. The group
itself acts trivially on matching-orbit IDs so one can divide
those base-point choices by common translations. Multiple
vertex normalizer maps inducing the same matching-orbit
permutation do not affect the canonical orbit test.

| Type | Vertex orbit sizes | Eligible matching orbits | Raw factorization covers | Normalizer reps |
|---:|---|---:|---:|---:|
| 0 | 8+4 | 69 | 34560 | 380 |
| 1 | 8+2+2, equal | 21 | 0 | 0 |
| 2 | 8+2+2, distinct | 13 | 0 | 0 |
| 3 | 8+2+1+1 | 13 | 0 | 0 |
| 4 | 8+1+1+1+1 | 21 | 0 | 0 |
| 5 | 4+4+4, dependent | 91 | 9216 | 62 |
| 6 | 4+4+4, independent | 107 | 9792 | 259 |
| 7 | 4+4+2+2, equal | 123 | 6912 | 176 |
| 8 | 4+4+2+2, distinct | 73 | 0 | 0 |
| 9 | 4+2+2+2+2 | 3 | 0 | 0 |

The 877 representatives are for marked group actions, not
asserted to be distinct among abstract one-factorizations.
An independent census reconstructs the cosets literally as
sets of group elements, independently enumerates every matching
orbit, and counts complete covers directly on the 66 physical
edges. It also enumerates all normalizer actions on the orbit
catalog, verifies submitted representatives are valid, checks
their orbits are disjoint and sums their orbit cardinalities.
Those sizes equal the exhaustive raw counts independently
for all ten types, verifying full representative coverage.

## Rooted unsigned test and complete exclusion

The 12×12 array of 6×6 permutation blocks for the unsigned
quotient is described by
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
The twelve columns incident to a fixed root row label vertices
of K12. The other-class rows identify with their two root
neighbors, one for each edge. Each other row class is a perfect
matching and hence an edge colour. A nonroot column in class j
contains one other row of the root row's class (the anchor)
and a spanning 2-factor on K12−j. The 2-degree comes from meeting
each root column k≠j in exactly two rows; one edge per colour
comes from the permutation blocks. Each class j therefore
furnishes a partition of K12−j into five rainbow 2-factors.
Two nonroot columns from distinct classes have two common
rows, one an anchor iff the anchors agree. Their factor
intersection size is 1 with matching anchors, or 2 otherwise.
Thus a necessary condition on every pair of partitions is that
its 5×5 intersection table has each row and column a permutation
of (1,2,2,2,2), even without consistent anchor assignments.

Enumerate one edge per colour with degrees bounded above by 2
to generate every rainbow 2-factor in each deleted class.
Choose a not-yet-covered edge and recurse on its covering
factor to exhaust all five-factor partitions. Compare every
0→1 pair; extend the surviving ones to class 2 and test every
0→2 closure. One scan directly generates all three domains;
another translates the full domain at 0 by two separate group
elements (which genuinely preserve each underlying factorization,
as checked independently) and independently chooses from those
domains. Neither assumes that any group element carries a
chosen partition to another chosen partition.

For all 877 candidates: 437,954 factors, 253,592 partitions,
488,542,194 ordered 0→1 pairs, 6,952 compatible links and 1,912
two-step paths; none passes 0→2. Both complete scans agree on
all rows. Together the orbit census and the rooted incompatibility
exclude the stated subclass before signing.

Run `sh replay.sh` with a C++17 compiler, Python 3 and Lean; point
TMPDIR at an isolated workspace directory. Lean checks the
finite subgroup/weight arithmetic, not the incidence arguments
or either larger scan.
