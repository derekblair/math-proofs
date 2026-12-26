# Order 12: no order-three automorphism of a derived K12 factorization

**Theorem.** In an order-12 elation semibiplane, the 1-factorization of K12
derived at any root row cannot admit an order-three vertex permutation.
This is an unsigned theorem and does not assume that any graph symmetry
extends to an incidence automorphism. Together with the separate order-5,
order-7 and order-11 exclusions, every local K12 factorization must have
2-group automorphism group. The full order-12 involution subcase and
unrestricted existence remain open.

## Root geometry and test

Use the 12 by 12 block model of elation semibiplanes with 6×6
permutation blocks from [Moorhouse, Planes, Semibiplanes and Related
Complexes](https://ericmoorhouse.org/pub/planes.pdf). A root row meets
one root column per column class. Each pair of root columns meets in
exactly one other row, and these 66 rows identify with the edges of K12
on the column-class labels. Their 11 row classes induce perfect
matchings because every root column meets one row in each class.
Label these matchings by colors. The five other rows in the root
row's own class are anchors.

For each column class j, the five non-root columns give a partition
of K12−j into spanning 2-factors: at each k≠j, such a column meets
the root column of class k in two edge rows, and each edge row outside
the star at j occurs in a unique non-root column of class j. Each 2-factor
is rainbow (one edge per other row class) and has one anchor. Two such
columns from distinct column classes have two common rows, one an
anchor iff they share an anchor. Therefore two deleted-class partitions
have a 5×5 intersection matrix whose rows and columns each have the
entries (1,2,2,2,2) in some order. Dropping consistency of the 1-position
bijections across different pairs is a relaxation, so eliminating
all such relaxed solutions suffices.

## Complete order-3 starter census

An order-3 vertex permutation has m=1,2,3,4 disjoint 3-cycles. Among
the 11 colors there must be f≥2 fixed colors, with f=2 mod 3. If the
number of fixed vertices u=12−3m is odd there is no invariant matching:
a fixed vertex must have a fixed mate. This rules out m=1 or m=3.
For m=2 there are six fixed vertices. Every edge between them belongs
to an invariant matching (uniqueness of its color), so each fixed
vertex sees exactly five invariant matchings. The 3-cycles, however,
must be paired equivariantly in each invariant matching: an odd
cycle cannot be matched internally. There are only three possible
cross-cycle alignments and each can occur in at most one color. This
rules out m=2 without enumeration.

For m=4 identify vertices with four copies of Z/3 and use the simultaneous
+1 shift. All 66 unordered edges are free orbits of size 3 (an
order-3 element cannot swap two endpoints, and none is fixed). There
are 22 edge orbits: four within one vertex orbit and 18 between distinct
vertex orbits. An invariant perfect matching pairs the four vertex
orbits in two pairs with a shift on each pair. It uses exactly two
cross-cycle edge orbits, so at most nine colors can be fixed; the only
possible f are 2,5,8.

Enumerate all perfect matchings by choosing the least unmatched vertex
and every available mate. Each non-invariant matchings' color orbit
contributes precisely six distinct free edge orbits (otherwise its
translates repeat an edge), and using six is sufficient to cover all
those edge orbits disjointly. Keep one matching per individual shift
orbit: this gives 1,926 representatives in 1,695 orbit masks, and
27 invariant matchings.

For each f enumerate edge-disjoint invariant packs, then use one
representative per symmetry orbit of packs. The symmetry group acting
here permutes the four cycles, shifts their coordinates independently,
and multiplies all four coordinates by a common unit mod 3. The
simultaneous shift acts trivially on invariant packs and on starter
shift-orbits, so its quotient yields the 1,296 maps used in the code.
These maps normalize the shift, so canonizing by them cannot lose a
new isomorphism class of underlying factorization.

The remaining free edge orbits are covered exactly by choosing starter
masks that include the first uncovered edge orbit and avoid earlier
ones. Enumerate all choices of matchings having those masks and
normalize under the stabilizer of the selected invariant pack. Then
include its invariant matchings and all three translates of each
starter. This exhaustive recipe generates every factorization in the
subclass, whether or not the original order-3 automorphism extends.

| Fixed colors | Invariant packs | Pack orbits | Unreduced covers | Complete representatives |
|---:|---:|---:|---:|---:|
| 2 | 297 | 3 | 8464 | 783 |
| 5 | 10854 | 30 | 732 | 286 |
| 8 | 1944 | 10 | 30 | 17 |

The total 1,086 agrees with the prior number of factorization classes
whose automorphism group order is divisible by 3, from
[Dinitz–Garnick–McKay, Table 1](https://cs.anu.edu.au/~Brendan.McKay/papers/garnick.pdf).
Our covering proof does not rely on that agreement.

## Exhaustive search result

Enumerate a rainbow factor in a deleted class by choosing one edge of
each color and maintaining degrees at most 2. Since all selections have
11 edges on 11 vertices, every completed choice is precisely a
2-factor. Enumerate its partitions by branching on the unique factor
through a yet-uncovered edge. Then scan compatible pairs for classes
0,1 and 1,2. The main implementation generates classes 1,2 by translating
their domains (all choices remain independent). Across all 1,086 roots:
521,058 factors and 248,028 partitions at deleted class 0; 329,230,988
Cartesian 0→1 pairs, 1,056 compatible links, 11 0→1→2 paths, and one
surviving 0→2 check.

For this unique row (#627 in zero-based deterministic enumeration),
the direct search generates 455 factors and 129 partitions for deleted
class 3. None is compatible **even with the surviving class-0
partition alone**. Thus the complete instance is infeasible without
any orientation, signing or anchor-cycle consistency tests.

The independent C++ implementation uses different edge indexes and
branch heuristics, generates the domains in classes 0,1,2 directly,
and scans both relations without translation assumptions. It matches
every main scan row and independently verifies the class-3 rejection.
Lean checks the finite cycle-type arithmetic without axioms; it does
not recheck the large scans or formalize the incidence reduction.
