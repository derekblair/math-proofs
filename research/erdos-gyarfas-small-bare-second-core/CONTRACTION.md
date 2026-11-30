# A cap-free second-contraction bound in terms of bare vertices

Let \(G\) be a finite connected simple cubic graph with a polyhedral
cellular embedding in a closed connected surface of Euler characteristic
\(\chi\). Assume \(G\) avoids simple cycles of lengths 4, 8, 16 and 32.
Contract original facial triangles, marking their images, to obtain
the first core \(G_1\). Call a vertex of \(G_1\) bare if it is neither
marked nor on a facial triangle of \(G_1\), and let \(b\) count these
vertices. Then
\[
 |V(G)|\le \frac{682}{3}b-210\chi.
\]
In particular if \(b=0,\ \chi\ge0\), there must be a cycle of one of
the four target lengths. This is independent of the total number of
vertices outside original facial triangles, and does not require the
second core to be entirely composed of double-triangle modules.

## The second contraction is legitimate

Use the [surface-independent first contraction
lemma](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
It gives a simple cubic polyhedral \(G_1\), in which a cycle of
length d with j unmarked vertices lifts original lengths
[2d−j,3d−2j]. Every facial triangle of \(G_1\) has exactly one
unmarked and two marked vertices: zero or two unmarked would
lift C8 or C4 respectively, and an all-unmarked facial triangle
would already have contracted at the first step. These triangles
are disjoint, since two that meet share an edge and give a
4-cycle with at most two unmarked vertices, lifting C8.

Contract all of them. No loop appears, since a triangle in a
simple graph cannot have an extra internal edge. A parallel
pair between two triangle modules would give a first-core C4
using one edge in each triangle; a parallel pair between a
triangle and an uncontracted vertex would give a first-core C4
using two triangle edges. Either has at most two unmarked
vertices and lifts original C8. Parallel edges between two
uncontracted vertices were already absent. Thus the second
core \(G_2\) is simple and cubic. Each remaining first-core
face meets each contracted triangle, if at all, in one edge,
so its boundary just merges disjoint consecutive pairs and
stays simple. A shortened length below three would give a
loop or parallel edges, already excluded. Shrinking disjoint
facial disks preserves cellularity and the surface. To check
polyhedrality, if two surviving faces touch the same contracted
triangle they use two different triangle edges. The common
corner of those edges is incident to the external edge already
shared by the two faces; hence the new shared point is on the
image of their pre-existing shared edge. This creates neither
extra isolated intersections nor extra shared edges.

There are three vertex types in \(G_2\): bare \(U\) (one original
vertex), untouched first marks \(M\) (three original vertices),
and second marks \(S\) (seven original vertices; one unmarked
and two first marks in their first-core triangle). A cycle's
internal traversal options are 0 at U, 1–2 at M, and 2–6 or
3–6 at S. At S, the two external edges of the cycle identify
two distinct ports on its first-core triangle. With the
unmarked port and a marked port the direct route gives 2–3,
and the route via the other mark gives 4–6. With both marked
ports, the direct route gives 3–5 and the route via the
unmarked port gives 4–6. Call this last pair of ports long.
Every S has exactly one long facial corner, since there
are three incident facial corners, one per pair of ports.
Thus for a simple second-core d-cycle with m vertices M,
s vertices S, and k long traversals, all original lengths
\[
 [d+m+2s+k,\ d+2m+6s]
\]
exist, by independent choices inside disjoint modules.

## Clean short faces

Call a face clean if it contains no bare U and dirty otherwise.
On a clean d-cycle the interval above is [2d+s+k,3d+4s].
The permitted clean types (s,k) for d≤8 are:
\[
\begin{array}{c|l}
d=3,4&\text{none}\\
5 & (0,0),\ (4,3),(4,4)\\
6 & (3,2),(3,3)\\
7 & (2,1),(2,2)\\
8 & (1,0),(1,1).
\end{array}
\]
Two distinct faces which meet share exactly one edge; their
union is a disk with simple boundary of length the sum of
their lengths minus two, retaining all vertices. The table
below lists sufficient ranges for that boundary when both
faces are clean. All cases give an original target via the
interval with \(0\le k\le s\), independently of which
corner becomes long after the merge.

| Face pair | Boundary d | Boundary s | Target |
|---|---:|---:|---:|
| Two all-M pentagons | 8 | 0 | 16 |
| Two mixed pentagons | 8 | 6–8 | 32 |
| Pentagon, hexagon | 9 | 3 or 5–7 | 32 |
| Pentagon, heptagon | 10 | 2 or 4–6 | 32 |
| Pentagon, octagon | 11 | 1 or 4–5 | 32 |
| Two hexagons | 10 | 4–6 | 32 |

An all-M pentagon and a mixed pentagon cannot share an edge:
the mixed pentagon has only one M, so no MM edge. Hence clean
pentagons and hexagons are collectively independent. In
addition every edge of a clean pentagon meets a dirty face
or a clean face of length at least nine.

## Density bound and local charge

Let \(p_c\) count clean pentagons, and \(C_7,C_8\) count clean
heptagons and octagons. Euler gives
\(p_c=6\chi+\sum_{F\ne\mathrm{clean\ pent}}(\deg F-6)\).
Apply the preceding incidence bound to \(5p_c\) to obtain
\[
 5C_7+10C_8+\sum_{\substack{F\text{ clean}\\d\ge9}}(4d-30)
            +\sum_{F\text{ dirty}}(4d-30)\le-30\chi.
\]
Let \(D\) be the sum of face degrees outside the clean pentagons
and clean hexagons. A clean face of degree ≥7 has degree at most
3/2 times its coefficient on the left, and every dirty face
satisfies \(d\le(3/2)(4d-30)+5(9-d)_+\). Hence
\[
 D\le -45\chi+5\sum_{F\text{ dirty}}(9-d)_+ .
\]
All clean pentagon/hexagon incidences go to the faces counted
by D, so the total sum of face degrees is at most \(2D\).
Cubicity now gives
\[
 |V(G_2)|\le -30\chi+\frac{10}{3}\sum_{F\text{ dirty}}(9-d)_+ .
\]

Allocate \((9-d)_+\) from each dirty face equally to its bare
vertices. Any per-vertex rate above 2 must be on one of the
following face types. The possibility of a triangular face
with no S is discarded, since such a face would have been
unchanged by the second contraction and was itself contracted.

| d | U,M,S counts | Long corners | Rate |
|---:|---|---:|---:|
| 3 | 1,0,2 | 2 | 6 |
| 4 | 1,2,1 | 1 | 5 |
| 5 | 1,4,0 or 1,0,4 | 0 or 4, respectively | 4 |
| 6 | 1,2,3 | 3 | 3 |

These possibilities follow by calculating the cycle interval;
for d≥7 no rate exceeds 2. At a fixed bare vertex, any pair
of the expensive incidences would have to share an edge
from that vertex, by cubicity. Both types contain exactly
one U, so the other endpoint is M or S. If it is S, both
require a long corner there, impossible. If it is M, the
only possible pairs are drawn from the square, the M-only
nonbare pentagon, and the hexagon in the last table. Their
union boundary types exclude all six unordered pairs
(with repetition):
\[
\begin{array}{c|c|c}
\text{degrees}&(d_{\rm boundary};\,U,M,S)&\text{target}\\
4,4&(6;\ 1,3,2)&16\\
4,5&(7;\ 1,5,1)&16\\
4,6&(8;\ 1,3,4)&32\\
5,5&(8;\ 1,7,0)&16\\
5,6&(9;\ 1,5,3)&32\\
6,6&(10;\ 1,3,6)&32.
\end{array}
\]
Again the forbidden interval works for any \(0\le k\le s\).
The boundary still contains all vertices of the two faces;
only the common edge lies in the interior. Therefore at
most one expensive face contributes at each bare vertex.
Its charge is at most 6 and the other two incident faces
each contribute at most 2. This proves
\(\sum_{F\text{ dirty}}(9-d)_+\le10b\). We conclude
\[
 |V(G)|\le 7|V(G_2)|-6b
 \le 7\bigl(-30\chi+\tfrac{100}{3}b\bigr)-6b
 =\tfrac{682}{3}b-210\chi .
\]
The first inequality uses the module sizes and subtracts
six at each bare vertex, which contributes one original
vertex rather than seven. For nonnegative \(\chi\) and \(b=0\)
the asserted absence of all four target lengths would make
the nonempty graph have nonpositive order, contradiction.

Topology is written, not Lean-formalized. The companion
arithmetic checks both palettes, the pair tables, and the
charge conversion.
