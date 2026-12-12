# Exact visibility / PB exclusion of signed exception case 62:23433

This is one signed configuration within the support-28 order-62
degree profile (9,9,10,10) in the Erdős #151 investigation. It is
not a closure of all one-high cases, the full profile, or the conjecture.

The previous residual packet with |P23|<=2 and D<=3 gives exactly one
labeled-isomorphism representative, involving only the four exceptions.
Its signed edge budget has no high or low edge touching any ordinary
vertex. Consequently all 24 ordinary vertices have degree eight and
the pure Wagner link, and every edge incident to an ordinary vertex
has exact selected codegree three. seed-build.js replays just the packet
generator in both enumeration orders and dumps this unique seed.

For every ordinary vertex, its visibility mask is the subset of the
four exceptions adjacent to it. The membership census enumerates
all integer multisets of 24 masks meeting the exact marked-link
projections of all four exceptional charts, excluding masks
containing an exceptional triangle (a K4 with that vertex).
There are 12. Wagner neighbor-slot occupancy rejects one: at each
ordinary vertex of mask m, neighbor slots can only use ordinary
vertices with the corresponding intersection with m, respecting
class population caps.

The colored-edge/triangle ledger rejects three more. Its bounded
variables count ordinary edges by visibility pair, ordinary triangles
by visibility triple, and distributions of the allowed projected
Wagner or exceptional chart patterns at each type. Equalities match
neighbor incidences, per-edge ordinary triangle incidences
(three minus the number of shared exceptions), ordinary triangle
incidences seen in the vertex's projected link, and each exceptional
chart's projected ordinary-edge incidence counts. A triple sharing one
exception is forbidden by K4-freeness; an edge sharing an adjacent
exception pair is forbidden for the same reason. The verifier checks
each exact rational inequality y*b > sum_j cap_j max(0,y*A_j) for the
corresponding bounded nonnegative-variable linear system Ax=b. No LP
or floating-point implementation is needed to verify these certificates.

For each of the eight remaining visibility distributions, graphsat2.py
constructs a Boolean pseudo-Boolean formula with exact degrees, exact
edge codegrees, no K4, and exact exceptional links. It also uses a
necessary condition on ordinary neighborhoods: any two nonadjacent
vertices in a Wagner link share a link neighbor. The implemented
condition applies to a known nonedge between an exception and an
ordinary vertex when an ordinary center sees both. This is only a
relaxation of full pure-Wagner neighborhoods, so its unsatisfiability
is sufficient. All eight formulas return UNSAT before any lazy cuts.

One may lexicographically sort adjacency rows inside each visibility
type, comparing outside the corresponding pair of vertices. Choose
a labeling with lexicographically minimal upper-triangular adjacency
word under permutations within each type. A transposition of two such
vertices would produce its first difference at the first column
outside that pair on which the rows differ. This would decrease the
word if the earlier row had 1 and the later had 0, proving the
used symmetry restriction is sound.

Run ./replay.sh with Node, Python, and the native libz3.so.4 library.
The replay hashes every Boolean formula and reruns the QF_FD solver.
Z3's UNSAT results are computer-assisted and are not Lean proofs.
The rational ledger certificates are replayed separately in exact
integer/rational arithmetic.
