# A boundary-color test for reciprocal paths

In the selected-minimal support-28 reduction, let a,b be nonadjacent
exceptional vertices and let P be their common **high** ordinary neighbors.
Every u in P has two common-neighbor slots adjacent to both a,b in its
ordinary chart; these are low, have exactly a,b as chart neighbors,
and all four other nonparent slots are exclusive to one parent, two on
each side. For u,v in P, any edge uv occupies such a common slot and its
only triangle completions are a,b. Thus G[P] has maximum degree two,
is triangle-free, and its edges are precisely the reciprocal bridges.

Let U be a path component of G[P] with at least two vertices. Delete
edges incident to U and fix any monochromatic-triangle-free 2-coloring
of the remaining graph. For each endpoint u, let x_u be its single
common slot outside P. Call the endpoint constrained if boundary
edges a x_u,b x_u have opposite colors; its forbidden ordered pair is
their color pair, in parent order a,b. Internal vertices have no
common slot outside U.

The partial coloring extends if at least one endpoint is unconstrained,
or if the two forced endpoint patterns have the parity of an alternating
sequence on U. (In particular, an odd number of vertices requires
matching forced endpoint patterns; an even number requires opposite ones.)
Indeed, color the two parent spokes alternately (0,1) and (1,0) down U,
choosing the phase to avoid each forbidden endpoint pair. Color edges
to exclusive-side vertices opposite the respective parent spoke.
Triangles containing a parent and an exclusive slot are then safe.
Nonparent triangles with exactly one vertex in U can only use
two exclusive slots on opposite sides: a common slot has only a,b as
neighbors in the ordinary chart, while two exclusive slots on the same
side cannot be adjacent without a K4. Thus their two colors at U differ.
At an external common slot x_u, a single edge u x_u must meet the
triangle constraints for a and b. At most one side demands a color,
because the boundary pair is not the forbidden pair, so one can meet
the demand. Finally, a reciprocal bridge belongs only to the triangles
through its two parents, and the parent-spoke colors already differ at
its ends. There are no remaining triangles.

For edge-minimal triangle-Ramsey F, any external coloring must therefore
constrain both endpoints, with parity-incompatible forced patterns.
For a component of even order, this means equal forbidden ordered
pairs; for a component of odd order, opposite pairs. An even reciprocal
cycle is unconditionally removable by the same extension with no
external common slots. This is only a necessary condition on other
path components and is not in itself a proof that they are removable.

Two unconditional corollaries use only the incidences of the external
common slots. An odd-order reciprocal path with x_u=x_v is removable:
one boundary pair cannot force opposite endpoint patterns. An even-order
path with distinct adjacent x_u,x_v is also removable: if both had the
same opposite-colored boundary pair, the triangles a x_u x_v and
b x_u x_v would demand conflicting colors for x_u x_v; hence the
necessary parity obstruction cannot occur in a valid exterior coloring.
