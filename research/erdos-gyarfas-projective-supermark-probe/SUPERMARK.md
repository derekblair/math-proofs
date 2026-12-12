# A second triangular contraction and its exact remaining triangle type

Work in the marked core of the first facial-triangle contraction. Assume the
original graph lacks 4-, 8- and 16-cycles. Every core facial triangle has
two marked vertices and one unmarked vertex, and distinct core facial
triangles are vertex disjoint: any two sharing a vertex of a cubic map
also share an edge, contrary to the nonadjacency of the small core faces.

Contract all these facial triangles, marking each new vertex as a
*supermark*. Simplicity is preserved. Two connecting edges between distinct
triangular faces would produce a core 4-cycle through at least one marked
vertex on each triangle, because every pair of vertices on either triangle
contains a mark. Two connecting edges from a triangular face to an outside
vertex likewise yield a core 4-cycle using all three triangle vertices via
the two-edge path inside it, hence at least two marks. However any original
core 4-cycle must have exactly one mark. The proof that the quotient is
cubic, polyhedral, and cellular is the same as for the first contraction:
surviving shared edges absorb every newly identified intersection vertex.
For clarity, a boundary cannot shrink below length three here either:
no length-4 core face is adjacent to any length-3 core face, and every
other surviving face has at least five edges, of which at most half are
contracted along disjoint triangles.

In the original graph, a supermark expands as two disjoint triangular
gadgets plus one ordinary vertex, seven vertices in total. Its three
external half-edges have two *marked ports* (on the two first-round
triangles) and one *ordinary port* (on the ordinary vertex). Inside this
seven-vertex gadget, simple paths joining both marked ports realize all
lengths 3 through 6. The one-edge core route expands to lengths 3--5,
and the route via the ordinary vertex expands to lengths 4--6. Paths
joining a marked to the ordinary port realize lengths 2 through 6:
the direct core route expands to lengths 2--3 and the route via the
other marked vertex to lengths 4--6. The finite script independently
enumerates all literal paths in a labeled copy of the gadget.

For a triangle in the second core, write s for the number of supermarks
and k for the number of first-round marks not in a supermark. Start with
its three ordinary core edges. Every supermark used contributes an
independent length in its path interval above; each first-round mark
contributes an independent length in [1,2]. Therefore the resulting
original lengths fill their summed interval. If s=1, its lower
endpoint is at most 3+3+k<=8 and its upper endpoint at least 9, so
the triangle gives C8. If s=2 and k=1, its interval contains 16.
If s=3 it contains 16 as well. For s=2 and k=0, the upper endpoint is
15, and the lower endpoint is at most 8 unless both supermarks use
a marked-to-marked route; in that last case it is 9. A facial triangle
with no supermark would be an unchanged first-core facial triangle,
but all those were contracted. Thus the only facial-triangle type
not excluded after two contraction rounds is exactly two supermarks
and one ordinary vertex, using both marked ports at each supermark.
This is only a necessary exceptional type, not a claim of global
realizability or a complete result for original maps with facial triangles.
