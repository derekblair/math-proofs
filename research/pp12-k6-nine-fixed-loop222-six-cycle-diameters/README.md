# Nine fixed colors: six-cycle loop(2,2,2), all three loop pairs diameters

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into three colors of size two each.
3. Collapsing each transposition pair, the moved-color projection is
   a six-cycle.
4. Within each loop-bearing color, the two blocks whose transposition
   edges occur in that color are opposite on the six-cycle.

This is the entire specified diameter-only subclass of loop-(2,2,2).
Neither the other six-cycle distance multisets nor the two-triangle cases
are covered; this is not a full nine-fixed-color or plane-existence result.

## Why the roster is complete

After collapsing the six transposition pairs, the moved color and its conjugate
come from a simple spanning 2-factor, here a six-cycle. A moved color
cannot use a transposition edge or use both physical edges of an alignment
between two collapsed blocks: it would share those edges with its conjugate.
Residual capacities for the invariant colors are one on a projected edge and
two elsewhere. The three loop-bearing colors occupy the disjoint pairs
of opposite cycle vertices. For each of these colors, choose one of the
three perfect matchings on its four remaining blocks. The other six
invariant colors are loop-free perfect matchings on six blocks. To
fill the residual capacities after choosing the loop-bearing colors,
the primary recursion subtracts all residual copies of its next
selected edge at once; the independent recursion tries each of
the fifteen loop-free matchings' multiplicities in order.
The support stabilizer preserves the diameter-only filter. Both
independent enumerators yield exactly 23 normalized skeletons meeting it.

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
out by the earlier local bound |Aut| <= 2. The exact set of skeleton IDs and counts are in the independent literal
receipt. The complete free total is 2,517.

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
extension of the local vertex involution to an actual plane. Both solvers reject all 2,517 representatives. The primary uses 27 empty domains and 2,490 exact zero-pair joins; the alternate uses 28 empty domains and 2,489 exact zero-pair joins. No fallback or rooted survivor remains. Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 2,517 cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.

The primary roster is regenerated from source and checked by SHA-256;
the independent producer then checks that roster against the complete
alternate physical quotient. The two rooted logs are included as split
deterministic gzip/base64 text and replayed byte for byte.
