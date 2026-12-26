# Nine fixed colors: six-cycle loop(4,2), short-color loops at distance two

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into colors with counts four and two.
3. Collapsing each transposition pair, the moved-color projection is
   a six-cycle.
4. Both blocks whose transposition edges belong to the size-two loop
   color lie at distance two along the projected six-cycle.

This is the entire specified distance-two subclass. The adjacent and opposite six-cycle subclasses and the
two-triangle projection were separately excluded. Together the packets
exhaust all 8,024 free cases for f=9 and the loop profile (4,2).
Other loop profiles, the complete nine-fixed-color case, and
order-12 plane existence are not settled by this result.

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
the fifteen loop-free matchings' multiplicities in order. Each keeps only the case where the two-loop blocks are at cyclic
distance two; the support stabilizer preserves this condition. The sole
cross edge in the four-loop color is then off the projected six-cycle:
it reads a residual multiplicity of two and uses one copy, leaving
exactly one copy for the seven loop-free colors. Both independently
find ten skeletons, with indices 2, 18, 19, 68, 80, 85, 87, 127, 134, and 151.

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
out by the earlier local bound |Aut| <= 2. The ten free counts are
48, 512, 512, 256, 512, 512, 512, 224, 256, and 256, totaling 3,600.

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
extension of the local vertex involution to an actual plane. Both solvers reject all 3,600 representatives. The primary uses 3,590 exact zero-pair joins and ten fallbacks; the alternate uses four empty domains, 3,586 exact zero-pair joins and ten fallbacks. In both fallback logs the aggregate is 77 links and zero two-step paths; no residual remains. Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 3,600 cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.

The primary roster is regenerated from source and checked by SHA-256;
the independent producer then checks that roster against the complete
alternate physical quotient. The two rooted logs are included as split
deterministic gzip/base64 text and replayed byte for byte. The Lean
arithmetic receipt also records the disjoint total 4,424 + 3,600 = 8,024
with the previously covered two-triangle, adjacent, and opposite cases.
