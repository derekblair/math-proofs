# A four-face closure and an infinite-order barrier

See PROJECTIVE.md for the full projective fullerene result, which
removes the hypothesis about nonfacial dual triangles.

## Order-independent theorem

Let G be a finite simple cubic graph polyhedrally and cellularly
embedded on a connected closed surface. Assume its dual is a
simplicial triangulation in which every graph triangle is a triangular
face. If every primal face has degree five or six, then G has a simple
cycle of length 8 or 16.

More generally, suppose every primal face has degree at least five,
and let R be the sum of (d-6) over the faces of degree d>=7. If G has
neither an 8-cycle nor a 16-cycle and the surface has Euler
characteristic χ, its order N obeys
```
N <= min(10χ+32R, 30χ+(64/3)R).
```
For projective plane χ=1, this is a uniform bound when total large-face
excess R is bounded. Without bounding this excess the theorem is not a
global closure. In contraction terminology these are all-bare results:
they do not transfer without accounting for marked cycle lifts.

### Why the selected faces yield simple cycles

Polyhedrality and cubicity imply any two faces sharing a vertex share
an edge: at a cubic vertex any two distinct facial sectors share an
incident edge. Distinct faces share at most one edge. Thus a dual
induced path on four vertices gives a disk patch of four faces, by
gluing successively along the sole edge to the existing patch. The
length of its simple boundary is the sum of the four face degrees minus
six. A dual induced triangle plus a leaf likewise gives a disk patch:
the dual triangle is facial, so the three primal faces meet at a common
vertex. The first two are glued along one edge, the third is glued
along two consecutive boundary edges at that common vertex, and the
leaf meets the result in just one edge. This boundary length is the
sum of the four degrees minus eight. The absence of additional dual
adjacencies prevents extra vertex identifications by the cubic fact
above.

### Closure and discharging

Write P for pentagons and H for hexagons, thought of as dual vertices.
Two adjacent P give boundary length 5+5-2=8, so assume P vertices are
independent. The link around an H vertex is a six-cycle and has no
chords: a chord would make a nonfacial graph triangle with its center.
Among any four or more selected positions in a six-cycle there are
three inducing an edge plus an isolated position. This elementary
claim is also checked for all 22 masks by check.py. Consequently, if
any H has four or more H neighbors we get a dual 4-vertex induced
triangle plus leaf, all hexagonal, with boundary 24-8=16.

Call an H clean if all its neighbors are P or H, and dirty otherwise.
With four H neighbors already excluded, a clean H has at least three
P neighbors; independence forces exactly three P and three H,
alternating. Two adjacent clean H have exactly two common neighbors
(the faces on either side of their dual edge), both P. Their third
P neighbors must be distinct, and neither can see the other H since
that gives an additional common neighbor. With P independent, these four
vertices induce a P-H-H-P path with boundary 5+6+6+5-6=16. Thus every
H neighbor of a clean H is dirty. If every face is pentagonal or
hexagonal then there are no dirty H, hence no clean H either. A
triangulation cannot consist entirely of independent P vertices.
This proves the theorem on every indicated closed surface.

In general let C and D be the clean and dirty counts and B the number
of faces of degree >=7. Every clean H has three dirty H neighbors and
every dirty H has at most three H neighbors, so C<=D. Also 3C<=5P
by counting the clean H–P edges. Every dirty H touches a large face,
so D<=sum_large d = R+6B<=7R. Euler and cubicity give P=6χ+R,
N=2(F-χ), and B<=R. Then
```
F = P+C+D+B
  <= min(6χ+16R, 16χ+(32/3)R).
```
Substituting yields the bound. No orientability or face-size upper
bound enters this argument.

## Exact infinite-order barrier to earlier relaxations

Start with the simplicial complex on six vertices with these ten faces:
012, 013, 024, 035, 045, 125, 134, 145, 234, 235.
Each edge is in two triangles, each vertex link is a five-cycle, and
the connected complex has Euler characteristic one. The classification
of closed surfaces therefore gives the projective plane. Replace every
triangle by its usual four midpoint triangles, consistently along
shared edges, and iterate j times. The complex remains a simplicial
projective triangulation. The original six vertices retain degree five;
all newly created vertices have degree six (the two old endpoints and
four neighboring edge midpoints). No old vertices are adjacent after
one iteration, so the degree-five vertices are independent.

The midpoint subdivision has no nonfacial graph triangles. A graph
triangle with an old vertex consists of two subdividing vertices for
incident old edges spanning a face, so is one of that face's corner
triangles. A graph triangle with no old vertex is three old edges,
pairwise cofacing. Three pairwise incident edges either form a
3-cycle (which must be an old face, since any two already coface) or
share a common vertex. The common-vertex case would give a 3-cycle
inside its cyclic link, impossible at degree at least five. Hence
every all-new graph triangle is an actual central triangle.
Simpliciality plus the dual construction ensures the resulting cubic
maps are simple and polyhedral: two primal faces intersect along the
single dual edge between their centers if any, with no isolated
additional shared vertices.

At every j>=1, the cubic map has order N=10*4^j, six pentagons,
N/2-5 hexagons, 30 primal vertices of incident face degrees (5,6,6),
and N-30 of type (6,6,6). Keep every vertex unmarked. No one-face,
edge-adjacent two-face, or vertex-centered three-face disk boundary
has length in {4,8,16,32}; their lengths are respectively 5/6, 9/10,
and 11/12. All neutral-port balances are automatic (only UU occurs),
and decorated contact capacities/Hall are met by the actual face
adjacencies with UU endpoints. This is a genuine map witness, not just
an LP optimum. These are **not** counterexamples: the four-face theorem
produces a length-16 simple cycle in each.

The previous degree-8 incidence relaxation with aggregate long-face
tail set to zero even permits every even order N>=40, although actual
maps are only asserted at orders 10*4^j here. Use counts
```
(x_U5, x_U6, star_566, star_666, chi) = (6,15,30,10,1) + t*(0,1,0,2,0)
b=N=40+2t, T=0, all other variables zero.
```
The checker substitutes the anchor and a homogeneous ray into the
published count/star/color-cut/packing row generator. Hall presence
bounds are also seen directly for this two-palette support: each of
six pentagons requires five distinct hexagon neighbors (available);
a hexagon can use both colors of target face (all pair contacts involve
the single UU slot signature). All absent palettes have presence zero.
The explicit maps satisfy every incidence, packing, and port constraint
recounted above, independent of the affine model. Thus a closure
argument based only on those rows cannot give an absolute order bound.
The new four-face constraint eliminates this particular ray; other
rays, mixed contraction types, nonfacial dual triangles, and the
unrestricted conjecture remain open here.

## Replay and trust boundary

Run `python3 check.py`. The checker uses integers or Fractions,
checks 22 local masks, constructs midpoint levels 0–3, checks the
manifold links and one to three face supports, and traces an actual
16-cycle at each nonbase level checked. It checks the affine anchor
and direction against all generated degree-8 rows. The proof above
supplies the all-level induction and the topology arguments; those
are not Lean-verified. No SAT or LP solver is used for replay.
