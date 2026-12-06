# Nine fixed colors: two-triangle loop(4,2), short-color loops split

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into colors with counts four and two.
3. Collapsing each transposition pair, the moved-color projection is
   two triangles.
4. Both blocks whose transposition edges belong to the size-two loop
   color lie in different projected triangles.

The entire specified subclass is covered. Together with the previously
excluded same-triangle branch (296 free representatives), this exhausts
both projected-triangle placements for the loop profile (4,2), totaling
1,088 free representatives. The six-cycle projection and the other loop
profiles are not covered by this statement. No full nine-fixed-color or
order-12 projective-plane conclusion follows.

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
split-triangles filter precisely when the two-loop blocks do not form a
projected edge. This filter is invariant under the support stabilizer, which includes
component exchange. Both independently find exactly seven skeletons, with ordered catalogue
indices 182, 183, 184, 194, 207, 208, and 212.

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
local bound |Aut| <= 2 rules out nonfree orbits. The seven exact free counts are, in order, 96, 224, 96, 224, 20, 20,
and 112. Both circuits also agree on all nonfree orbit histograms.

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
join. Primary counts: 791 zero pairs and one fallback. Alternate counts: one empty domain, 790 zero pairs and one fallback. Both fallbacks enumerate exactly one compatible link and no two-step paths, so no triangle or four-way comparison is needed. Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 792 cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.

The primary roster is regenerated from source and checked by SHA-256;
the independent producer then checks that roster against the complete
alternate physical quotient. The two rooted logs are included as split
deterministic gzip/base64 text and replayed byte for byte. The shared
certificate arithmetic (296 + 792 = 1,088) joins the two projected-triangle
loop-(4,2) placements without merging different structural profiles.
