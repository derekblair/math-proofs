# A complete nine-fixed-colors local involution subclass

No derived K12 one-factorization of an order-12 elation semibiplane
has a fixed-point-free involution fixing exactly nine colors and
whose six transposition edges constitute one fixed color. Both
types of the remaining paired color orbit are covered, including
the two-triangle case with its relative phase. Other nine-fixed
loop profiles and other color counts are not excluded.

## Projected paired color orbit

An invariant color either contains a pair's transposition edge
(a loop after collapsing pairs), or pairs two blocks with one of
two equivariant alignments. The positive loop counts always
partition six into even sizes. Here the one all-loop color is
present, so all other invariant colors are no-loop perfect
matchings on the six blocks.

The two nonfixed colors are M and its common-flip conjugate.
M cannot contain a transposition edge, which would also occur
in its conjugate. It cannot contain two edges between the same
two blocks: that bijection of two-point pairs is invariant under
their simultaneous flip, giving overlap again. Each block has
degree two upon collapsing M, so its projected support is a
simple spanning 2-factor: a 6-cycle or two triangles. Each
projected edge uses one of the two physical alignment orbits;
the other alignment must be used by an invariant color.
Accordingly the nine invariant colors in this case (including
the forced all-loop color) must cover residual multiplicities
one on that support and two on other block edges.

In an oriented cycle, let t at each vertex be the endpoint bit
used for its outgoing edge in M. Its incoming edge uses the
opposite bit. Thus the alignment on edge i→j is
a(i,j)=t(i)+t(j)+1 over F2. Its XOR around every cycle equals its
length modulo two. Conversely these equations propagate every
t from one freely chosen start bit per component. The common
flip changes all start bits together and only exchanges the
two colors. One relative start-bit phase therefore remains
for two triangles, while a 6-cycle has none. Neither producer
drops that phase.

## Exact bounded skeleton and free-cover census

Take one literal representative of each of the two cycle types
and normalize by its stabilizer in S6. Given the loop profile,
choose its loop-bearing matchings, subtract their edge
multiplicities, and enumerate the residual no-loop matchings.
The primary recursion satisfies the chosen edge's remaining
demand at once; the independent recursion assigns each of the
15 no-loop matching multiplicities in order. The all-loop
profile has five normalized skeletons for the 6-cycle and
two for two triangles. They are exactly indexed 0,16,66,77,124
and 181,206 in the two complete structural lists.

For each cross edge, encode the alignment of its first
occurrence: the nonfixed orbit when applicable, or the first
ordered invariant color otherwise. The other occurrence
is complementary. These are 15 alignment bits with cycle
constraints and the additional explicit relative phase in
the two-triangle case. Changing vertex-pair gauges applies
an ordinary cut to alignment bits and also changes the phase
by the XOR of the two component-start flips. Exchanging
duplicate invariant colors changes only the bits on their
supports, disjoint from the nonfixed orbit's support.
There is no additional pure-gauge stabilizer: a cut lying
in that duplicate span has no edges on the projected cycles,
hence its generating vertex flips are constant on each
component. On a single cycle this is the common flip;
with two triangles unequal constants change the phase.

The primary normalizer action permutes alignment bits, adjusts
for first-versus-second occurrence, and carries the phase with
the outgoing endpoint bits (including a flip on reversed
orientations). The independent producer instead constructs
literal physical edges in another star gauge (root block 2
instead of 0), physically permutes endpoints under block
permutations, recomputes both component start bits, and
normalizes again. It independently reconstructs the complete
gauge and duplicate-exchange quotient, and verifies exactly
one submitted representative per free orbit. Both counts
agree on the entire tested subclass:
238 free cases for 6-cycles and 26 for two triangles.
Nonfree implies a vertex automorphism outside the marked
involution, forbidden by the earlier local bound |Aut|≤2.
No extension of the marked action to any partition is assumed.

For planning the primary circuit also records results for
other structural loop profiles in CENSUS.log (47,326 predicted
free reps overall). Those other alignment/profile outputs
are not the independently certified roster and no rooted
exclusion of them is claimed here. The independent exact
profile and rooted rosters in this packet are only the seven
all-loop skeletons, totaling 264 cases.

## Complete rooted exclusion

In the unsigned elation semibiplane block model of
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf),
root-neighbor columns are K12 vertices, outside-class rows
their pairs, and other row classes perfect-matching colors.
Nonroot columns of a deleted class j define five rainbow
2-factors partitioning K12−j, each with one anchor in
the root row's class. Nonroot columns in different classes
share two rows, one a common anchor iff their anchors agree.
Thus each row and column of the overlap table between two
deleted partitions must permute (1,2,2,2,2). Comparing
these tables without common anchor names is a relaxation.

Choose one edge per color on K12−j with all degrees at
most 2 (then exactly 2 at eleven edges), and branch on
an uncovered edge to enumerate all rainbow partitions.
The primary adaptive solver visits pair representatives
4,6,8,10 in that order and translates whole partner
domains; the alternate reverses the order and generates
partner domains directly with independent edge indexing
and branch rules. They only reject early on an empty
exact domain or an exhaustive zero-pair join. Otherwise
they exactly check choices at three and, if needed, four
of the deleted vertices. Positive probes or skipped
size-budget tests are not rejections.

Each solver rejects all 264 indexed candidates: 186
by exact zero pair and 78 by fallback. Those fallbacks
have 327 links, three two-step paths and zero triangles.
Thus no residual requires a fourth domain. The replay
checks the independent census and both source solvers
on all of their inputs. Lean verifies generic rejection
implications and the finite cycle parity computation,
not the geometric model or exhaustive circuits.
