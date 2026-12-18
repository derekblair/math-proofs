# Order-12 elation quotients: excluding all order-four local automorphisms

No 1-factorization derived at any root row of an order-12 elation
semibiplane admits an order-four vertex permutation. This excludes
the unsigned quotient subclass before any signing, without assuming
that the local symmetry acts on the quotient or on the rooted
partition choices. Together with the previously excluded local
automorphism orders 3,5,7,8,11, every surviving group is elementary
abelian, possibly trivial. See the final section for a rank bound.
This does not settle all order-12 elation semibiplanes or planes.

## Root invariant and finite test

The unsigned quotient has a 12×12 array of 6×6 permutation blocks with
same-class distinct row/column pairs meeting in 0 entries and different-class
pairs in 2. See [Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
Fix a row; its twelve incident columns, one in each class, are
the vertices of K12. Every pair of these columns meets one other
row, and every row outside the root class meets two root columns,
so these 66 other rows are the edges. Every other row class is
a perfect matching, since each root column meets it once. These
matchings partition the edges and define eleven colours.

Each nonroot column in class j has one of five anchors (the other
rows of the root class). Its other incidences give a rainbow 2-factor
of K12−j: its intersection with every root column k≠j gives degree
two at that vertex, and permutation blocks give one edge per colour.
The five factors partition K12−j. Between distinct class partitions,
each pair of columns has two common rows, including an anchor iff
their anchors coincide. The resulting 5×5 factor intersection table
has every row and column a permutation of (1,2,2,2,2). Testing this
without requiring global compatibility of the anchor permutations is
a relaxation: infeasibility under that weaker test suffices.

## Exhaustive order-four census

An order-two automorphism of a K12 factorization has at least four
transpositions; see [Seah–Stinson, Lemmas 4.2–4.3 and Table 2](https://doi.org/10.1090/S0025-5718-1988-0929557-1).
For a short argument, an involution with k transpositions and f>0 fixed
vertices fixes precisely f−1 colours: the fixed vertices must pair
among themselves in each fixed colour, and every edge between them
has a fixed colour. Since those colours also match the 2k moved
vertices internally, f−1≤2k−1 implies k≥3. For k=3, each fixed colour
uses at least one of only three transposition edges, because the
non-internally-matched pairs are grouped two at a time. But f−1=5.

The square of an order-four permutation has two transpositions
per 4-cycle. Thus it must have two or three 4-cycles. With two
there may be two 2-cycles, one 2-cycle and two fixed points, or
four fixed points. For each possible type use one consecutive
canonical cycle decomposition. Every factorization with such a
symmetry is conjugate to an invariant factorization of that form.

Generate every perfect matching, then partition them into orbits
under the canonical permutation. Keep exactly the eligible orbits,
whose matchings are pairwise edge-disjoint. Their union is a disjoint
union of graph edge-orbits; an exact cover of the edge-orbits by
eligible matching-orbits is equivalent to an invariant factorization.
A depth-first cover search branches on one uncovered edge-orbit and
every eligible subset covering it. At full cover retain the smallest
sorted set of matching-orbit IDs under the normalizer.

The normalizer permutes cycles of the same length, independently
shifts a base point in each cycle, and applies the same invertible
power (1 or 3) on every cycle. These are exactly the maps conjugating
the generator to itself or its inverse: the target cycle and target
base point determine each map. The common shift lies in the generated
group and acts trivially on matching-orbits; hence one can set the
shift at the first 4-cycle to zero. Even if two returned representatives
are isomorphic via a nonnormalizing map, both may be retained safely.

| Vertex cycles | Edge orbits | Eligible matching orbits | Effective normalizer maps | Labeled covers | Representatives |
|---|---:|---:|---:|---:|---:|
| 4+4+4 | 18 | 709 | 192 | 70784 | 390 |
| 4+4+2+2 | 20 | 399 | 128 | 4608 | 76 |
| 4+4+2+1+1 | 20 | 565 | 64 | 18688 | 328 |
| 4+4+1+1+1+1 | 22 | 783 | 384 | 69120 | 222 |

The counts agree with [Seah–Stinson, Table 3](https://doi.org/10.1090/S0025-5718-1988-0929557-1), but our coverage does not depend on their census. An
independent producer enumerates matching-orbits with different edge
coordinates and performs raw exact cover on the 66 physical edges
rather than on edge-orbit masks. An independent orbit checker verifies
all representatives are valid, their normalizer orbits disjoint, and
the sizes of those orbits sum to the independently counted raw
covers. This establishes complete representative coverage separately
from the canonical retention algorithm.

## Complete compatibility scan

For each of 1,016 representatives and deleted vertex 0, enumerate
rainbow 2-factors by requiring one edge of each colour and keeping
all vertex degrees at most 2. Eleven edges on eleven vertices
force all degrees to equal 2. Branch on a single uncovered edge
at a time to exhaust all five-factor partitions. Translate the
entire domains to deleted vertices 1 and 2 in the first 4-cycle.
This does not identify or correlate partition choices in those
different domains; all Cartesian pairs are tested. The independent
scan regenerates the domains directly, with different edge coordinates
and alternative branch ordering.

Aggregate totals: 502,535 deleted-0 rainbow factors; 256,823
deleted-0 partitions; 334,203,407 Cartesian 0→1 comparisons; 1,244
acceptable 0→1 edges; 68 two-step paths. None of those paths
passes the remaining 0→2 intersection test. All orbit representatives
are therefore infeasible before imposing signing.

## Rank consequence

Combining the local prime-order exclusions with this result and the
order-8 result forces every nonidentity element to have order 2.
Such a finite group is elementary abelian, because (xy)²=1 implies
xy=yx. Its action on any orbit of size 2^d has permutation image of
rank d: an abelian transitive action is regular after taking the
quotient by the stabilizer (point stabilizers all coincide). Any
collection of vertex orbits covering at least five vertices has
trivial common kernel, since a nontrivial involution fixes at most
four vertices. Hence its ranks d sum to an upper bound on the group rank.

Enumerating the sizes (powers of two, summing to twelve) shows every
possible orbit partition has a collection of total size at least five
and summed rank at most four. If the group rank could be four, the
only vertex orbit shape is 4+4+4. In fact, an orbit of size 8 forces
rank≤3; with a 4-orbit and any orbit of size 1 or 2, those two give
rank≤3; with only size 1 or 2 choose at most three size-2 orbits or
fill with singleton orbits until covering five vertices, again rank≤3.
The finite checks, including the order-four type arithmetic, are
kernel-verified in Lean without additional axioms. The larger scans
and incidence reduction are not formalized in Lean.

Run `sh replay.sh` with Lean 4, Python 3 and a C++17 compiler. Set
TMPDIR to an isolated workspace directory.
