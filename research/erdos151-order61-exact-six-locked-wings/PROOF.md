# Exact-six surviving colors require locked anti-pool edges

Use the order-61 setting of the exact-six interface atlas and its inherited
#179 bounds, including the R47 wing equality. The old colored subgraph is
the core with both endpoint stars deleted. Choose any good coloring of that
proper subgraph. The following are necessary in a minimal core.

1. At least one 2K2 ambient anti-pool has two common vertices each attaching
   to two anti vertices in the core. There are four other common vertices
   with one attachment. Call such an anti-pool tight. All four anti vertices
   in it have ambient wing codegree three, core degree eight, and exactly
   four ambient lone neighbors. Every ambient nonlone edge at those
   vertices belongs to the core. For the 2K2–P4 pair the two double attachment
   sets on the tight side intersect in exactly one anti vertex.
2. In every 2K2 anti-pool, both internal matching edges belong to the core
   and their colors in the old subgraph are opposite. Each edge is locked:
   a triangle in the old subgraph containing it has both other edges the
   opposite color. Thus each 2K2 anti-pool needs two outside witnesses,
   one per internal edge; the witness triangles are distinct, even if
   their third vertices coincide.
3. For a tight 2K2 side facing a 2K2 or P4 side, its witnesses' third vertices
   are outside both closed ambient anchor neighborhoods. When facing P3,
   a witness third vertex inside the opposite anchor neighborhood must be
   a P3 endpoint of core degree eight and ambient wing codegree two. No
   such P3 endpoint can witness both tight matching edges.

## Exact color refinement and locking

The test uses the reference interface atlas's exact downsets: for each side
and central edge color t, a position mask belongs to the downset iff it is
disjoint from the positions forced to t by some valid wing assignment.
The two sides extend iff some t and a mask on the left can be paired with
its complement on the right. The earlier atlas source and its preservable
counterwindows are unchanged. This refinement adds to each exact interface
a literal geometry tag and, on 2K2 only, a bit for whether its two internal
old edge colors are equal. Geometry tag 0 or 1 is the number of doubles;
with two doubles it is 2 plus the size of the intersection of their
attachment sets. Internal anti-pool maximum independent size two ensures
no triple attachment. The prior 3/6 incidence caps permit at most two
doubles on any side, since total attachments are at most eight.

Retain duplicates unless both interface words and both tags agree, and
permute the common positions of the right side across all 6! labelings.
The exact comparison finds only failed pairs with at least one 2K2 tag
at least 2, and none with an equal-color bit on any 2K2. All failed
2K2–P4 pairs have 2K2 tag exactly 3. Every test is on the unchanged set
of necessary incidence profiles, every old edge color, and every relative
position correspondence. The integer log contains the full failure types.
There is no dominance thinning.

In a tight 2K2, the four available anti vertices each have exactly one
ambient internal edge and at most two attachment edges. The actual
attachment total eight forces two each, so their ambient wing codegree
is exactly three. Each is in an allowable independent anti-pair. The
R47 wing bound now forces core degree eight and equality; its known
equality conclusion forces four lone neighbors and all ambient nonlone
edges at that vertex into F.

The two matching edges on a 2K2 side need not have been core edges
a priori (when testing a side, every missing ambient internal edge is an
artificial constraint with an arbitrary old color). If either were
artificial, choose its label to match the other, thereby guaranteeing a
joint extension, contradicting minimality. So both are real, and their
old colors must differ. If either can be flipped in isolation while
preserving the old good coloring, doing so makes the labels equal,
again guaranteeing extension. The only thing preventing such a flip
is an old triangle around that edge whose two other colors are the
opposite color. This proves the witnesses are genuine F-triangles,
not ambient fake edges. Two disjoint matching edges cannot belong
to one triangle. Their third vertices are neither center (deleted
stars, or nonadjacency to opposite anchor), nor a common vertex (that
would create a K4 with the local anchor), nor inside the same anti-pool
(which has only the matching). In fact no third vertex belongs to
the local ambient anchor neighborhood: together with the two matching
endpoints and the anchor it would form a K4.

## Witness location using legal anti-pair cuts

For a tight anti vertex x, choose any allowed independent anti-pair
containing it. The #179 two-anchor cut can combine this freely with
every allowed opposite anti-pair. The surviving x already loses exactly
the local anchor and its three ambient link neighbors, since no adjacent
vertex of the local anchor is retained alongside x. At order 47 the
wing bound is tight, so x cannot lose any further neighbor: its augmented
color degree sum is at least 12 and its lone degree at most 4, so residual
degree at least 8, while original ambient degree at most 12. Consequently
x cannot be adjacent to any opposite ambient anti vertex that can be
omitted in at least one opposite pair. An ambient but non-core anti
vertex is omitted in every such cut. All vertices in an opposite
2K2 or P4 can be omitted in some independent pair. In P3 the endpoints
are retained in its unique independent pair, and its middle is omitted.
The opposite anchor itself is not adjacent to x by definition.

Thus the only possible witness third vertex w in an opposite ambient
anchor neighborhood is a P3 endpoint. The cut retains w and deletes
one endpoint of the witness's tight matching edge (each allowed 2K2
pair contains one vertex from each matching edge). This erased vertex
is outside the opposite anchor's neighborhood, hence is in addition
to the opposite anchor and the c_G(vw) inevitable erased neighbors
counted for w. The same R47 degree minimum therefore gives
f(w)+c_G(vw)≤10; since f(w)≥8 and c_G(vw)≥2, both must be equalities.
If w witnessed both matching edges it would lose two extra neighbors
instead of one on every cut, which would imply f(w)+c_G(vw)≤9, impossible.

These are additional necessary conditions and an exact recoloring escape
if a matching edge is not locked. They do not rule out the remaining
witness geometry, higher-support branches, or order 61. The interface
predecessor's genuine local nonextension counterwindows remain valid.
No graph-level Lean or priority claim is made.

Primary and pinned inputs: [#179 at eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef](https://github.com/derekblair/math-proofs/tree/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef), and the exact-six interface atlas. The earlier R47 result uses [Angeltveit, Theorem 1](https://doi.org/10.37236/12936). No new external premise is added.
