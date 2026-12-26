# Nine fixed colors: two-triangle loop(4,2), both short-color loops together

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into colors with counts four and two.
3. Collapsing each transposition pair, the moved-color projection is
   two triangles.
4. Both blocks whose transposition edges belong to the size-two loop
   color lie in the same projected triangle.

This is the entire specified subclass, not merely two selected representatives
of a larger subclass meeting all four conditions. The complementary
split-across-triangles branch and the six-cycle branches are not excluded here.
No order-12 projective plane or complete nine-fixed-color conclusion follows.

## Why the roster is complete

After collapsing the six transposition pairs, the moved color and its conjugate
come from a simple spanning 2-factor, here two triangles. A moved color
cannot use a transposition edge or use both physical edges of an alignment
between two collapsed blocks: it would share those edges with its conjugate.
Residual capacities for the invariant colors are one on a projected edge and
two elsewhere. The two loop-bearing colors occupy disjoint four- and
two-element loop sets. Their loop-free parts are respectively the unique
matching on the complementary two blocks and one of the three matchings on
the complementary four. Each remaining invariant color is a loop-free perfect
matching of six blocks. The primary recursion subtracts all residual copies
of its next selected edge at once; the independent recursion tries each of
the fifteen loop-free matchings' multiplicities in order. Each uses the
same-triangle filter precisely when the two-loop blocks form a projected
edge. This filter is invariant under the support stabilizer, which includes
component exchange. Both independently find exactly two skeletons, with
deterministic catalogue indices 185 and 209.

For an oriented cycle, write t(v) for the endpoint bit used by the moved
color at the outgoing edge of v. Its incoming edge uses the other endpoint,
so the alignment bit on v→w is t(v)+t(w)+1 in F2. Thus the alignment XOR
around a triangle is one. Reconstruction from these equations leaves one
start bit per component; common flip swaps the two moved colors and leaves
one relative phase after quotienting. The primary circuit carries this
phase explicitly after pair flips and block permutations (including
component exchanges and reversals). The independent literal circuit
reconstructs the actual physical matchings, moves all twelve endpoints,
extracts both start bits in a different star gauge, and checks exactly one
physical representative per free orbit. Exchanging duplicate invariant colors
acts only on their disjoint support bits, and such support bits vanish on the
projected cycles. A cut in that span forces vertex flips to be constant on
each cycle, and distinct constants on the two cycles change the relative
phase. Thus the gauge and color quotients have no hidden extra stabilization.
A nontrivial stabilizer in the support permutation action gives a vertex
automorphism outside the marked fixed-point-free involution. The earlier
local bound |Aut| <= 2 rules out nonfree orbits. The two exact free counts
are 240 and 56, with 32 and 16 order-two stabilizer orbits respectively.

## Rooted exclusion

Use the unsigned elation semibiplane model of
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](
https://ericmoorhouse.org/pub/planes.pdf). Root-neighbor columns are K12
vertices; outside-class rows are their pairs; other row classes are the
matching colors. For each deleted vertex j, five rainbow 2-factors partition
K12−j. Factors from two deleted partitions have one common K12 edge if their
root anchors agree and two if their anchors differ. Therefore every row
and column of their overlap table must permute (1,2,2,2,2). Discarding
the actual anchor names only relaxes a necessary condition.

Each solver enumerates one edge of each color with degree at most two on the
eleven vertices (thus exactly two), then branches on an uncovered edge to
enumerate all partitions. The primary visits deleted-pair representatives
4,6,8,10, and translates the whole partner domain by flipping the endpoint
bits. The alternate visits them in reverse order and generates each partner
domain directly using independent indexing and branch rules. The translation
only uses invariance of the local factorization as a set of colors, not any
extension of the local vertex involution to an actual plane. Both reject every
candidate by an empty exact domain or a fully exhausted zero overlap-pair
join. Primary counts: 7 empty, 289 zero pairs. Alternate counts: 4 empty,
292 zero pairs. No fallback, triple test, or four-way comparison is needed.
Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 296 cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.
