# Independent audit of the eight-unmarked partial result

The Dreamer proof files in this packet cover quotient triangle counts T=0,
T=4 and T≥5, for finite connected simple cubic polyhedral projective-plane
maps with exactly eight original vertices outside facial triangles.
They prove existence of C4, C8 or C16 in those branches. The included
seven-unmarked scripts are independent control replays, not a replacement
for the existing seven-unmarked proof.

All five original JavaScript scripts were copied from their dated source
notes and replayed unchanged in a fresh directory. The graph reductions
were read separately from the arithmetic. In particular:

- Pair boundaries use the shared-edge property in a cubic polyhedral map.
  For two mutually disjoint facial triangles attached to a third face,
  their contact edges have no shared endpoints and the union boundary
  is simple. At a cubic corner, three faces form a disk with only the
  common corner removed from the boundary.
- A triangle-U contact edge uses a marked partner. For one face, such
  partners are distinct because facial triangles are vertex-disjoint.
  An additional triangle–pentagon contact uses the unique marked–
  marked edge of the triangle. This justifies the port and incidence
  budgets without treating anonymous U-count triples as embeddings.
- Under no C4/C8/C16, the exact lift for quotient length d with j U is
  [2d−j,3d−2j]. Thus quotient C8 can survive at j=5,6,7, but not 8.
  The written zero-triangle proof handles its equality case using
  the K6 triangulation and explicit quotient 6-cycles, rather than
  assuming an abstract face count constructs a map.
- A useful independent simplification: a 9-face containing a triangle
  U extends to a simple 10-cycle with the same U count, ruling out
  j=6,7 there. At T≥3 a 9-face cannot have j=8 either, since its
  single mark cannot partner the at least three triangle U.
  Consequently a quotient 9-face has at most one U in T≥3 branches.
  The Dreamer proofs sometimes retain a six-U 9-face as a conservative
  overapproximation; their eliminations need not realize that face.
- The bipartite dual count follows by taking the sphere double cover
  of the simple projective dual (and deleting irrelevant edges).
  A given pair of long faces can occur together at two triangle
  corners at most: the corresponding corners would be endpoints of
  their same unique shared edge.

These are scoped written proofs plus exact arithmetic controls; no
claimed full Lean formalization, unrestricted conjecture, or priority claim.
The new supplement THREE.md handles T=3; T=1 and T=2 remain open here.
