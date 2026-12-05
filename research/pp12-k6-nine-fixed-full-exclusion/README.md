# Nine fixed colors: six-cycle loop(2,2,2), remaining loop-pair distances

No derived K12 one-factorization of an order-12 elation semibiplane has
a fixed-point-free involution satisfying all the following:

1. Exactly nine of the eleven matching colors are fixed.
2. The invariant colors containing transposition edges partition those
   edges into three colors of size two each.
3. Collapsing each transposition pair, the moved-color projection is
   a six-cycle.
4. The multiset of cyclic distances between the joined blocks in the
   three loop-bearing colors is one of (1,1,1), (1,1,3), or (2,2,3).

These are the last remaining subclasses with exactly nine fixed colors.
Combined with the ten predecessor packets, whose exact independent
per-skeleton receipts are joined here, they exclude every local
fixed-point-free involution with exactly nine fixed matching colors.
The packet does not consider seven-fixed-color involutions or prove
whether an order-12 projective plane exists.

## Why the roster is complete

After collapsing the six transposition pairs, the moved color and its conjugate
come from a simple spanning 2-factor, here a six-cycle. A moved color
cannot use a transposition edge or use both physical edges of an alignment
between two collapsed blocks: it would share those edges with its conjugate.
Residual capacities for the invariant colors are one on a projected edge and
two elsewhere. The three loop-bearing colors occupy disjoint pairs of cycle vertices. For each of these colors, choose one of the
three perfect matchings on its four remaining blocks. The other six
invariant colors are loop-free perfect matchings on six blocks. To
fill the residual capacities after choosing the loop-bearing colors,
the primary recursion subtracts all residual copies of its next
selected edge at once; the independent recursion tries each of
the fifteen loop-free matchings' multiplicities in order.
The support stabilizer preserves the distance multiset. Both
independent enumerators yield exactly 83 normalized skeletons meeting these three filters.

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
receipt. The free totals are 3,600, 6,002 and 7,824, respectively: 17,426 in all.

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
extension of the local vertex involution to an actual plane. Both solvers reject all 17,426 new representatives. The primary uses 60 empty domains, 17,362 exact zero-pair joins and 4 fallbacks; its fallback log has 15 links, 1 two-step paths, 0 triangles, and no four-way survivors. The alternate uses 184 empty domains, 17,238 exact zero-pair joins and 4 fallbacks; its fallback log has 15 links, 1 two-step paths, 0 triangles, and no four-way survivors. Probe orders can legitimately produce different first-rejection types.

For future joins only, the unique 1 in each row of a compatible overlap
table gives the permutation matching common anchors. Any compatible triple
of actual deleted partitions must have the direct permutation equal to the
two-step composite. This strengthens the existing pairwise-margin relaxation.
The abstract implication is formalized in Lean; it was not needed or applied
to eliminate the 17,426 new cases here. Lean also checks generic rejection,
arithmetic, and finite alignment parity, not the geometry or exhaustive scans.

Replay with `sh replay.sh` in an environment with C++17, Python 3 and Lean.

The primary roster is regenerated from source and checked by SHA-256;
the independent producer then checks that roster against the complete
alternate physical quotient. The two rooted logs are included as split
deterministic gzip/base64 text and replayed byte for byte.

The independent `geometry.py` control enumerates all 15 pairings of the
six cycle positions directly from subsets of edges. It checks that the
five distance keys `111,113,122,223,333` are exactly the five dihedral
orbits, of sizes `2,3,6,3,1`, by expanding each literal representative
under all twelve symmetries. This classification concerns loop-pair
geometry only; it is not itself a rooted check.

The geometry control also has a short proof. Odd-distance pairs are
exactly those crossing between the two parity classes of cycle vertices.
There must be one or three, since each parity class has three vertices.
With one odd pair, the distance profile is 122 or 223; with three it is
111, 113, 133, or 333. Profile 133 cannot occur because two diameters
leave the third diameter, not an adjacent pair. There are two alternating
adjacent matchings (111) and one all-diameter matching (333). For 122,
fix the one adjacent pair as 01; the only remaining distance-two
matching is 24 and 35. For 113 or 223, fix the one diameter as 03.
The remaining adjacent matching is 12 and 45, and the remaining
distance-two matching is 15 and 24. Rotations normalize the distinguished
edge in each case. This proves there is no hidden geometry orbit within
a distance key.

## Literal full-roster join

The exact independent per-skeleton receipts from the ten previous packets
are copied verbatim here. Their source archive digests are in
`PREDECESSOR-ARCHIVES.txt`. `join-all.py` checks that the copies and the
new physical receipt are a disjoint partition of all 234 canonical
skeletons, agrees with the full primary census on every skeleton's both
free count and complete stabilizer histogram, and certifies the total of
47,326 free representatives. `profile-receipts.py` reconstructs colors
and their common-flip action directly from each literal new physical row,
walks the six-cycle to group by loop geometry independently of the
catalogue indices, and checks both exact scan receipts per geometry.
This packet's full replay recomputes the 17,426 new cases. Replay the
predecessor source packets for the remaining 29,900 rooted exclusions;
their copied summaries are used only for the exact disjoint join.

To verify the archived predecessor chain mechanically, place those exact
source archives together and run
`sh replay-predecessors.sh /absolute/archive/directory`. This checks each
archive hash and its copied receipt, then replays it independently.
Use `--check-only` as a second argument to audit archive hashes and receipt
identity without rerunning the older searches.
