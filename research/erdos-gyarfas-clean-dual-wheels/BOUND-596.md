# Shorter dual geodesic threshold for clean heptagonal maps

The diameter argument in HEPTAGONAL.md can be tightened. In the
simple triangular dual of a polyhedral cubic all-heptagonal map,
each edge has two facial triangles with **distinct** third vertices.
Indeed the primal edge has two distinct endpoints, and if the third
primal face at both endpoints were the same, it would share two
different edges with one of the primal edge's incident faces, which
is forbidden by the polyhedral face-intersection condition.

In a BFS from one dual vertex, choose an earlier-layer parent p
for every nonroot vertex v. The parent and the two distinct third
vertices of the facial triangles incident with pv are three
different neighbors of v already at distance at most depth(v)
from the root: both third vertices are neighbors of p. Thus
at most four of the seven neighbors of v reach the next BFS layer.
The root has at most seven first-layer neighbors. If the diameter
is at most four, there are at most 1+7(1+4+16+64)=596 vertices in
the dual. More than 596 faces therefore give a six-vertex
geodesically induced path in the dual. The same simple perimeter
argument as HEPTAGONAL.md makes a C32.

Combined with the clean-wheel classification this yields C8,
C16, or C32 for any clean 5/6/7-face map with more than 596 faces,
on any closed surface, under the other stated hypotheses. The
separate cover construction supplies sharp examples on the
cycle cutoff 32, not on the 596-face threshold. Lean checks
only the numerical bound below.
