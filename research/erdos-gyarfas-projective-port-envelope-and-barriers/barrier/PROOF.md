# A 78-vertex obstruction to the bound by 16

A literal finite connected simple cubic polyhedral projective-plane
map with exactly twelve vertices outside facial triangles has no
cycle of length 4, 8, or 16. It does have a 32-cycle, so this is
not a counterexample to the Erdős–Gyárfás conjecture. It witnesses
a real limitation to seeking only the first three target lengths
in this highly triangular class.

Start with a standard six-vertex triangulation of the projective
plane on underlying graph K6. The script chooses the lexicographically
first set of ten triangular faces covering each of the
fifteen edges twice. There are twelve possible labelled face sets,
all isomorphic by the exact permutation test. Its triangular faces
form a single orbit under its sixty automorphisms. Insert one new
dual vertex inside its first triangular face, joining it to the
three corners. Take the cubic dual of the resulting triangulation.
This second core has twelve vertices and a single facial triangle,
the dual of the inserted vertex.

Select one of the three vertices of that triangle as an ordinary
vertex. Expand each of the other eleven second-core vertices to
a facial triangle, one port per original incident edge. At each
of these eleven triangles choose one port to remain unmarked and
mark the other two. This yields the first core of order 34.
Finally expand the 22 marked vertices to facial triangles to obtain
order 78. The only facial triangles in the result are those final
22 inserted triangles (checked by literal face boundaries). Thus
there are exactly 78−66=12 unmarked vertices in the first core.
The selected port marking forces the two nonordinary vertices of
the second core's triangular face to use both marked ports along
that triangular face.

An original simple cycle confined to one expanded triangle
module or to one twice-expanded module has length 3 or 5–7,
and does not give 4, 8, or 16. Any other simple cycle crosses
each module's three-port cut in zero or two edges (the cut
parity is even), so traverses each visited module once in a
single path. It projects to a simple cycle in the second core.
The two marked ports of a twice-expanded module give possible
internal path lengths 3–6; one marked and the ordinary port
give lengths 2–6. These intervals follow by choosing either
of the two routes along its top-level triangle and independently
routing through each visited small triangle along one or two
internal edges. Hence a simple second-core cycle with length n
and v visits to twice-expanded vertices, of which z traverse
two marked ports, lifts exactly the interval [n+2v+z,n+6v].
These tests cover all relevant cycles: n≥9 gives lower bound
at least n+2(n−1)>16, since there is only one ordinary vertex.
The script finds 16 admissible port choices for each of the three
ordinary vertices, testing 3^9 choices per ordinary vertex.
These numbers count labelled choices, not nonisomorphic maps.

For additional independent literal verification, the script
expands one such admissible assignment and checks cellular surface
links, edges, pairwise facial intersections and Euler characteristic,
then checks exact simple cycles on the 78-vertex graph directly.
It finds no 4, 8, or 16-cycle and prints a literal 32-cycle.
No external cubic graph census is required. The topology is written,
not formally checked in Lean.
