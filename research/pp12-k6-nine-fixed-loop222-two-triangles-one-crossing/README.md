# Nine fixed colors: two-triangle loop(2,2,2), one loop pair crossing

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into three colors of size two each.
3. Collapsing each transposition pair, the moved-color projection is
   two triangles.
4. Exactly one loop-bearing color uses one block in each triangle for
   its transposition edges; the remaining two colors use within-triangle pairs.

This is the entire one-crossing subclass of loop-(2,2,2). Combined
with the independently replayed all-three-crossing result, it exhausts the
two-triangle projection for loop-(2,2,2), totaling 5,495 free representatives.
Other six-cycle profiles are not excluded here; this is not a full
nine-fixed-color or plane-existence result.

## Why the roster is complete

After collapsing the six transposition pairs, the moved color and its conjugate
come from a simple spanning 2-factor, here two triangles. A moved color
cannot use a transposition edge or use both physical edges of an alignment
between two collapsed blocks: it would share those edges with its conjugate.
Residual capacities for the invariant colors are one on a projected edge and
two elsewhere. The three loop-bearing colors occupy the disjoint pairs
of blocks forming one cross-triangle pair and one internal pair per triangle. For each of these colors, choose one of the
three perfect matchings on its four remaining blocks. The other six
invariant colors are loop-free perfect matchings on six blocks. To
fill the residual capacities after choosing the loop-bearing colors,
the primary recursion subtracts all residual copies of its next
selected edge at once; the independent recursion tries each of
the fifteen loop-free matchings' multiplicities in order.
The support stabilizer preserves the one-crossing filter, including
component swaps. In this support graph a loop pair is cross-component
exactly when it is not a projected edge. The two independent enumerators
yield exactly 14 normalized skeletons meeting the filter. The crossing count
must be odd, since each side has three vertices and the unused endpoints
on that side are partitioned into pairs. Thus each possible crossing
count is one or three.

For each oriented triangle, write t(v) for the endpoint bit used by
the moved color at the outgoing edge of v. Its incoming edge uses the
other endpoint, so each alignment bit on v→w is t(v)+t(w)+1 in F2,
with XOR one around each triangle. Reconstruction leaves one start bit
per component. Quotienting by the simultaneous flip exchanging the
two moved colors leaves their relative phase; that bit is retained.
The primary circuit handles vertex gauges and alignment relabeling in
one star, transporting the phase through component swaps and cycle
reversals. The independent literal circuit expands matchings, permutes
all physical endpoints, extracts both component start bits, and
normalizes in a different star gauge. Each checks its quotient by
exchanges of duplicate invariant colors: their supports avoid the
projected edges, so a cut in their span must give constant flips on each
triangle. Unequal constants change the relative phase, leaving only the
common flip as an undetected gauge. The two circuits agree on the
complete free and nonfree orbit histograms. A nonfree orbit would lift
to a vertex automorphism outside the marked involution, ruled out by the
earlier local bound |Aut| <= 2. The independent literal receipt lists all
14 skeleton IDs and counts, totaling 2,940 free representatives.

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
extension of the local vertex involution to an actual plane. Both solvers reject all 2,940 representatives. The primary uses 22 empty domains and 2,918 exact zero-pair joins; the alternate uses seven empty domains and 2,933 exact zero-pair joins. No fallback or rooted survivor remains. Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 2,940 cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.

The primary roster is regenerated from source and checked by SHA-256;
the independent producer then checks that roster against the complete
alternate physical quotient. The two rooted logs are included as split
deterministic gzip/base64 text and replayed byte for byte.

The exact join `join.py` compares the two disjoint independent per-skeleton
free-count maps with the complete primary (two triangles, loop-(2,2,2))
map. `CROSS-THREE-INDEPENDENT.log` is the byte-for-byte companion receipt
from the separate cross-three packet, not another search of that cohort.
The replay verifies this literal union as well as the new one-crossing
census and scans.
