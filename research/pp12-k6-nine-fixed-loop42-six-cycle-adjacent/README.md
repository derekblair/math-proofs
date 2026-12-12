# Nine fixed colors: six-cycle loop(4,2), short-color loops adjacent

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into colors with counts four and two.
3. Collapsing each transposition pair, the moved-color projection is
   a six-cycle.
4. Both blocks whose transposition edges belong to the size-two loop
   color lie at distance one along the projected six-cycle.

This is the entire specified adjacent-vertex subclass. The six-cycle
distance-two subclass is separate and is not excluded here. The
distance-three subclass was excluded by an earlier packet. The two-triangle projection for loop profile (4,2) was
handled in two earlier packets. This is not a full nine-fixed-color or
order-12 projective-plane result.

## Why the roster is complete

After collapsing the six transposition pairs, the moved color and its conjugate
come from a simple spanning 2-factor, here a six-cycle. A moved color
cannot use a transposition edge or use both physical edges of an alignment
between two collapsed blocks: it would share those edges with its conjugate.
Residual capacities for the invariant colors are one on a projected edge and
two elsewhere. The two loop-bearing colors occupy disjoint four- and
two-element loop sets. Their loop-free parts are respectively the unique
matching on the complementary two blocks and one of the three matchings on
the complementary four. Each remaining invariant color is a loop-free perfect
matching of six blocks. The primary recursion subtracts all residual copies
of its next selected edge at once; the independent recursion tries each of
the fifteen loop-free matchings' multiplicities in order. Each keeps only the case where the two-loop blocks are adjacent;
the support stabilizer preserves this condition. The sole cross edge in
the four-loop color then exhausts the one remaining alignment on that
projected edge. Both independently
find eight skeletons, with indices 1, 17, 47, 67, 78, 86, 125, and 152.

For an oriented cycle, write t(v) for the endpoint bit used by the moved
color at the outgoing edge of v. Its incoming edge uses the other endpoint,
so the alignment bit on v→w is t(v)+t(w)+1 in F2. Thus the alignment XOR
around the six-cycle is zero. Reconstruction leaves one start bit,
quotiented by the common flip exchanging the moved colors. There is no
relative phase in a single connected cycle; the two-triangle case would
require it. The primary circuit handles vertex gauges and alignment
relabeling in one star, while the independent literal circuit expands
matchings, permutes all the physical endpoints, and normalizes in a different
star gauge. Each checks its quotient by exchanges of duplicate invariant
colors: their supports avoid the projected cycle, so a cut lying in that
span must produce equal flips throughout the connected cycle, which is only
the common flip. The two circuits agree on the complete free and nonfree
orbit histograms for the selected skeletons. A nonfree orbit would lift to
a vertex automorphism outside the marked fixed-point-free involution, ruled
out by the earlier local bound |Aut| <= 2. The eight free counts are
28, 240, 240, 120, 240, 512, 256, and 120, totaling 1,756.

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
extension of the local vertex involution to an actual plane. Each solver rejects all 1,756 representatives: three empty exact domains, 1,752 exact zero-pair joins, and one fallback with precisely six links and no two-step paths; no rooted survivor remains. Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 1,756 cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.

The primary roster is regenerated from source and checked by SHA-256;
the independent producer then checks that roster against the complete
alternate physical quotient. The two rooted logs are included as split
deterministic gzip/base64 text and replayed byte for byte. The Lean
arithmetic receipt also records the disjoint total 2,668 + 1,756 = 4,424
with the previously covered two-triangle and distance-three cases.
