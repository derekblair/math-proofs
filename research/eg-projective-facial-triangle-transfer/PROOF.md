# From max-nine cores to projective cubic inputs with facial triangles

Use the max-nine marked-core theorem: every finite simple connected
cubic core with a polyhedral cellular projective embedding and
facial sizes five through nine, after truncating any marked vertex
subset, contains an 8-, 16-, or 32-cycle. The marked-core theorem
is a separate analytic and exact finite-check dependency.

**Transfer.** Let a finite simple connected cubic graph have a
polyhedral cellular projective embedding. Remove all original
facial triangles by contracting each to a marked core vertex.
If every remaining shortened face has size at most nine, and
no original length-eleven face shared edges with exactly two
of the contracted facial triangles, then the original graph
has a cycle of length 4, 8, 16 or 32. The contraction is carried
out only after excluding a 4-cycle, so all facial triangles
are disjoint. Equivalently, require core maximum facial size
at most nine and no nonagon with exactly two marked vertices.
The natural corollaries include every original input with
maximum face size nine, and every original input with
maximum face size ten in which each decagon shares an edge
with at least one facial triangle. We allow original facial
triangles in both statements. No full Erdős–Gyárfás or Lean
claim.

## Contraction topology and exact count

If two distinct triangles intersect, they share an edge:
at a shared vertex each uses two of the three incident
edges, so their two edge sets overlap there. A shared
edge gives a 4-cycle through the two distinct opposite
vertices. Thus after excluding the target length four the
facial triangles are vertex-disjoint. Each is a closed disk.
In pairwise disjoint small collared disks, replace its
triangular patch plus three external stubs by a Y with
the same three boundary ports, marking the Y center.
Such a local disk replacement preserves the embedding
surface and every exterior facial sector, removes just
the triangular face, and creates a cubic vertex.

The graph remains simple. A loop would be an external
edge between two vertices already adjacent in a triangular
block, impossible in the original simple graph. Two
parallel edges between two contracted blocks would give a
4-cycle using those two edges and one edge in each block.
If only one endpoint is a contracted block, use the long
two-edge path within its triangle and those two external
edges for a 4-cycle. If neither endpoint was contracted,
simplicity is inherited. Each triangle vertex has one
external edge, so the relevant ports are distinct.

Every remaining facial boundary meets a contracted triangle
in at most one common edge by the original polyhedral
property; even meeting at a vertex in a cubic embedding
implies sharing an edge. Thus its boundary makes just one
visit to the new vertex, and otherwise remains unchanged
outside the collars. Its sector replacement preserves a
disk face with a simple shortened cycle. If two distinct
remaining faces acquire a common contracted vertex, they
are two of the three sector faces at that triangle. They
already shared the unique exterior edge at the original
triangle corner between those sectors, and that edge
survives as their common edge. Therefore no extra isolated
or multiple face intersections appear and the core remains
polyhedral and cellular. It is connected by contraction.
The opposite Y operation is exactly triangle truncation,
recovering the original graph as an abstract graph.

For any remaining face let d be its shortened degree,
m the number of marked core vertices on its boundary.
Exactly m original shared triangular edges were shortened
(one per distinct triangle met). The original length is
exactly d+m. This proves the equivalent form of the
length-eleven restriction and both stated corollaries.
It also proves there is no unmarked triangular core face:
one would have been an unchanged original facial triangle,
already contracted.

## The small core face reductions

Assume the original graph avoids 4,8,16,32. Any length-d
simple core cycle containing m marked vertices lifts to
all lengths in [d+m,d+2m] by independent triangle route
choices. Thus the only possible three-sided core face is
T2 (two marks, since the zero case is absent), and the
only possible four-sided one is Q1 (one mark).
The standalone T2/N8/N9 reduction pinned by SHA256
`b9580364eaf4a01f2f47cfd0ad992c62beeeae999db097117decfb892b842ff0`
is included in this archive: a canonical T2 shield has
36,514 masks and only O2/N8/O2 survives; one more actual
N8 flank slot has 106 masks and kills all. Without T2
the N8/N9 argument transfers from the earlier isolated
nonagon checkpoint (a Q1–N8 edge is necessarily mixed,
so cannot occupy any of the seven consecutive doubly
marked edge seats). Thus the core now has no T2/N8/N9.

If Q1 survives, examine its unique marked corner. The
other two incident facial disks F,G are distinct and
share the third edge at the corner. Their sizes d,e
and mark counts m,n must permit mixed edges to Q1.
The exact two-face perimeter rule gives the possible
types P4,H3,B2,B3,O1,O2,N1,N2, before imposing the extra
no-N2 assumption; here P/H/B/O/N mean sizes 5..9.
There may be one or two marked vertices on the common
F–G edge, say t. This must also be compatible with the
pair perimeter d+e−2, m+n−t. Their actual common
corner ensures Q1, F, G form a disk with a simple
boundary: attach one disk by a single edge, and the
third by the two consecutive edges at the known joint
corner, with no other intersections by cubic polyhedral
incidence. The boundary has length d+e−2 and marks
m+n−1−t (subtract all shared endpoint marks, removing
the triple marked corner). With N2 absent there are
exactly six compatible arithmetic rows, and all six
have a forbidden lift. Consequently no Q1 occurs
under the stated condition. We do not assert that
Q1 is impossible without this condition.

The remaining simple connected projective core is
polyhedral, with all face sizes five through nine.
Its arbitrary marked truncation is the original graph.
The max-nine marked-core theorem now gives 8,16,32,
contradicting avoidance. Starting with an original
4-cycle instead already gave the asserted alternative.
