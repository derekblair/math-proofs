# A crossing-chord bound for projective cubic maps with few large faces

Let G be finite, simple, connected, cubic and polyhedrally cellularly
embedded in the projective plane, with all faces of degree at least
five. Write R = Σ_{f: d(f)≥7}(d(f)−6). If G contains neither an 8-cycle
nor a 16-cycle, then |V(G)| ≤ 58+18R. If its dual has no essential
triangle the bound improves to 40+16R. Here essential means that the
embedded loop is not contractible. Large face degrees are unrestricted.

These coarse bounds use only elementary local topology. In particular,
they do not assume that contractible nonfacial dual triangles are absent,
do not use any fullerene enumeration, and do not require a lower bound
on edge-width. The bounds do not solve the unrestricted conjecture.

## Face patches

The dual is a simplicial triangulation. Cubicity and polyhedrality
imply that two primal faces which meet share exactly one edge, unless
they are disjoint: any two distinct facial sectors at a cubic vertex
share an incident edge, and two faces cannot meet twice. A repeated
dual triangle would require three distinct common primal edges with
the same endpoints, contrary to primal simplicity.

Adjacent pentagons form a disk patch with simple boundary of length
8. We can therefore assume the degree-five dual vertices are
independent. Four hexagons whose induced dual graph is a triangle plus
a leaf, with that triangle facial, form a disk patch of boundary
length 16. Indeed the first two hexagons glue along an edge, the third
glues along the two consecutive edges meeting at the common primal
vertex, and the fourth along one edge. No unintended vertex
identification occurs, since a point contact always entails an edge
and the induced graph forbids extra adjacencies.

## A local topological obstruction

Suppose a degree-six dual vertex x has at least five degree-six
neighbors. In its cyclic link choose five such neighbors in
consecutive positions 0,1,2,3,4. This is possible both when exactly
one of six positions is unavailable and when all six are available.
Two consecutive positions form a facial triangle with x. If a third
chosen position is cyclically nonadjacent to both and there is no
chord from either to it, these three neighbors together with x
give the prohibited four-hexagon patch.

Write ij for the presence of the link chord between positions i and j.
Apply the preceding condition to the consecutive pairs and isolated
positions (01,3), (12,4), (23,0), and (34,1). This yields four clauses:
```
03 or 13
14 or 24
02 or 03
13 or 14
```
If 03 is absent there are chords 02 and 13. If 14 is absent there
are chords 13 and 24. If both 03 and 14 are present use those two.
In every case the two chord endpoints are distinct and alternate
around x. Each chord together with its two spokes from x forms a
simple embedded triangle. The two triangles share only x. Perturb
the arcs in a small disk about x: alternating endpoints give one
transverse intersection modulo two. A contractible loop bounds a
disk and intersects any closed loop an even number of times, so
both triangles are essential.

Thus every degree-six vertex with at least five degree-six
neighbors lies on an essential triangle. If any essential triangle
C exists, every other essential triangle meets C: the complement
of an essential simple closed curve in the projective plane is an
open disk. All those degree-six vertices are therefore in N[C].

## Counting

Let P,H,B count the degree-five, degree-six, and larger-degree dual
vertices. Euler curvature gives P=6+R and B≤R. The total incidence
at nonhexagons is
```
5P + Σ_{d≥7} d = 30+6R+6B ≤ 30+12R .
```
Every hexagon with at most four hexagonal neighbors consumes at
least two of these incidences. Thus there are at most 15+6R
such hexagons.

To bound the other hexagons, fix an essential triangle C. Put r(v)
for the number of incident edges from an outside neighbor v to C,
and t(v) for the number of facial triangles on a C-edge with third
vertex v. We have Σ t(v)=6, since C is nonfacial. For r=1,2,3,
t≤r−1: the first two cases are simplicity, and in the last case
three triangles would require a three-cycle within the cyclic
link of v of length at least five. Also Σ r(v)≤12+R, because
each C-vertex spends two incidences within C and its excess
degree above six is part of R. Hence |N(C) outside C|≤6+R
and |N[C]|≤9+R. There are at most 24+7R hexagons total.
With F=P+H+B and |V(G)|=2(F−1), the asserted bound follows.
When no essential triangle exists, all hexagons are in the
first group, giving the smaller bound.

## Trust boundary

`python3 check_crossing.py` confirms the local six-seat implication
over every possible chord choice and independently checks the
displayed integer bounds. The disk constructions and the
mod-two argument are written topology, not Lean-verified.
