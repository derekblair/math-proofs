# Two bare vertices in the projective plane, one on either χ=0 surface

Let G be a finite connected simple cubic graph with a polyhedral cellular
embedding in a closed connected surface of Euler characteristic χ, and let b
count the unmarked vertices of the first triangle contraction which do not
lie on a facial triangle of that contraction. Then G contains a simple cycle
of length 4, 8, 16, or 32 in either of these cases:

- the surface is the projective plane and b≤2;
- χ=0 and b≤1, including both the torus and Klein bottle.

The more general density statement below also applies when χ<0.
The planar graph case need not rely on these scopes: the corresponding
short-power existence for 3-connected cubic planar graphs is already
addressed by the known planar work, and we do not claim priority there.

## Weighted second core and all clean short faces

Assume all four target lengths are absent. Use the [second contraction
proof](CONTRACTION.md), which establishes the simple cubic polyhedral
second core, its module types U,M,S and the lifting interval
\([d+m+2s+k,d+2m+6s]\) for a simple d-cycle with m vertices M,
s vertices S and k long S traversals. The b vertices U are its bare
vertices. Call a face clean if it contains no U.

The preceding packet gives the complete clean short face palette:
there is no clean triangle or square; a clean pentagon has
either no S or four S, a hexagon three S, a heptagon two S,
and an octagon one S (with the long-corner restrictions there).
It also shows that a clean pentagon cannot touch any clean face
of lengths 5 through 8 and clean hexagons cannot meet each other.
The remaining clean short pairs are also impossible:
\[
\begin{array}{c|c|c}
\text{face lengths}&d\text{ on union boundary}&s\text{ on union boundary}\\
6,7&11&3..5\\
6,8&12&3..4\\
7,7&12&2..4\\
7,8&13&2..3\\
8,8&14&1..2 .
\end{array}
\]
Every row lifts C32 for any k between zero and s, since the
clean formula is \([2d+s+k,3d+4s]\). Polyhedrality says that
touching faces share just one edge; their union boundary is
simple and includes all their vertices. Consequently all clean
5- through 8-faces are collectively vertex-disjoint (meeting
even at a vertex implies sharing an edge in a cubic map).

## Sharper density

Let p count clean pentagons. Sum over the faces outside the
clean 5- through 8-faces, calling them outside faces. For an
outside face F of length d, set g(F)=⌊d/2⌋ if it is clean and
g(F)=⌊(d−1)/2⌋ if it is dirty. A face can meet the disjoint
clean short faces along at most g(F) of its edges. Indeed their
contact edges cannot have common endpoints. On a dirty face
the two edges at any bare corner cannot be contacts, reducing
the cycle of possible slots to a path of length at most d−2.
This leaves at most ⌈(d−2)/2⌉=⌊(d−1)/2⌋ choices.

The Euler identity for the pentagon count has \(p=6\chi+
C_7+2C_8+\sum_{\rm outside}(d-6)\), where \(C_i\) counts clean
i-faces. Count its 5p edges into outside faces. Writing
\(\alpha(F)=5(d-6)-g(F)\), this gives
\[
 \sum_{\rm outside}\alpha(F)\le-30\chi-5C_7-10C_8\le-30\chi .
\]
All clean short edge incidences go to outside faces, so
\[
 3|V(G_2)|=\sum_{\rm all\ faces}d
 \le \sum_{\rm outside}(d+g(F)).
\]
For clean outside d≥9, \(11(d+g)\le13\alpha\): for d≥10
use \(g\le d/2\) and \(42d\ge390\); for d=9 check equality
using g=4. For dirty faces the positive residual
\(R_d=\max(0,11(d+g)-13\alpha)\) at d=3,..,8 is
252,198,168,114,84,30 respectively, and is zero for d≥9.
Thus
\[
 33|V(G_2)|\le -390\chi+\sum_{F\text{ dirty}}R_d .
\]
Allocate each residual equally over its U vertices. A rate
above 84 occurs on exactly the same expensive face types
as the local table in the preceding packet: USS (both long),
UMMS (S long), UMMMM, USSSS (all long), or UM²S³ (all long).
That packet proves any pair of these cannot occur at one
bare vertex, either by conflicting long corners on their
shared U–S edge, or by the simple union lift across U–M.
One high rate is therefore at most 252 and the remaining
two rates at most 84 each. This gives the exact bound
\[
 \boxed{\ |V(G_2)|\le(140b-130\chi)/11\ } .
\]
In particular \(|V(G)|\le7|V(G_2)|-6b\le(914b-910\chi)/11\),
since each module has size at most seven and each bare one has
size one. The second-core statement is stronger for the census.

## Analytic small-cap consequences

For the projective plane with b≤1 the new density bound gives
at most 10/11 vertices, which is impossible. Even the preceding
weaker bound alone implies this scoped existence theorem:
\(-30+(100/3)b\le10/3<4\) and a nonempty simple cubic graph
has at least four vertices.

When χ=0 and b≤1, density gives \(|V(G_2)|≤140/11\).
Cubicity makes this order even, hence at most 12. The dual is
a simple triangulation (three distinct faces around each cubic
vertex; at most one shared edge for two faces). It would have
\(F=|V(G_2)|/2≤6\) vertices and \(3F\) edges; simplicity requires
\(3F≤F(F−1)/2\), hence \(F≥7\), a contradiction.

When χ=1 and b=2, the density bound gives \(|V(G_2)|≤150/11\),
and Euler and dual simplicity give \(F=1+|V(G_2)|/2≥6\), since
\(3F−3≤F(F−1)/2\) with \(F≥2\). Thus the only possible orders
are 10 and 12. The dual edge sets are exactly K6 or K7 minus
three edges. Up to relabelling, the absent edges in the latter
form a triangle, a claw, a four-vertex path, a two-edge path
plus an edge, or a matching.

## Exact projective check

The script enumerates sets of triangular triples covering each
dual edge twice, and keeps exactly those with a single cyclic
link at every vertex. The dual surface has χ=1 by its order,
so these are projective triangulations. The possible triples
are not repeated: two faces with the same triangular cycle
would fill both sides as an embedded sphere, impossible
in a connected projective surface. Subsets are generated
by selecting a not-yet-saturated edge and taking exactly
its remaining demand in available triangles; no other
triangle can use that edge after the branch. Vertex relabelling
by all permutations preserving the missing-edge graph
leaves one K6 and three K7-minus-three triangulations.

Recover each cubic dual's adjacency and facial cycles from
the triangulation links. Test every pair of bare positions
and every subset of the remaining vertices for S (the rest
are M). This is 11,520 support assignments in the first
map and 67,584 in each of the other three. For a given face
or simple cycle a support is possible only if at least one
\(0\le k\le s\) avoids all four target lengths. A triangular
face with no S is also impossible by the second-contraction
proof. The first three maps have zero supports surviving
the face tests. The fourth (a missing two-edge path plus
one edge) has four surviving those tests, but each fails
on a nonfacial simple cycle for every k. No long-port
consistency assumptions or unverified embedding cases
are needed. Thus this last projective case is excluded.

The finite controls are exact Python. Topological reductions
are written and not Lean-formalized.
