# Contractible 16-cycle packing away from prescribed projective vertices

Let G be a finite simple connected cubic graph polyhedrally and
cellularly embedded in the projective plane, every face having length
at least five. Put N=|V(G)| and R=Σ_f max(0,d(f)−6). If X is any q
prescribed vertices, then G has a family of pairwise vertex-disjoint
contractible simple 16-cycles, all disjoint from X, of size at least

```
max(0, ceil((N−58−18R−42q)/200)).
```

In particular, the conclusion does not assume absence of a short cycle,
a face-degree upper bound, or a lower bound on edge-width. When
N>58+18R+42q this survives *any* alterations supported inside small
disjoint disks at the vertices of X, as long as the embedded graph
outside those disks stays unchanged. This includes truncating each
marked degree-three vertex to a triangle, whether or not the resulting
embedding remains polyhedral. Nothing here settles the unrestricted
Erdős–Gyárfás conjecture.

## Many usable hexagon centers

Use the simplicial geometric dual D of G. Write P,H,B for counts of
vertices of degree 5, 6, and ≥7, respectively. The local patch and
crossing facts used below are proved in the
[face-excess supplement](https://github.com/derekblair/math-proofs/blob/9b7cfb8ad9feb061eb639e61848a9c1fdeb5dc19/research/eg-projective-large-face-excess/CROSSING.md).
For clarity, the crossing fact does not assume pentagon independence:
if a dual hexagon center has at least five hexagon neighbors, it either
lies on an essential triangle or serves as the center of an induced
triangle-plus-leaf of four hexagons, with its triangle facial. Indeed,
select five consecutive hexagon positions 0,…,4 in the six-seat link.
Unless one of the four candidate four-hexagon disk patches exists, the
required chords satisfy
`(03 or 13), (14 or 24), (02 or 03), (13 or 14)`. If 03 is absent,
02 and 13 cross in the cyclic order; if 14 is absent, 13 and 24 cross;
otherwise 03 and 14 cross. The corresponding two loop triangles have
mod-two intersection one, so both are essential. The disk patch in
the other case has a simple boundary of length 4·6−2·4=16. Point-only
intersections between chosen primal faces cannot cause extra boundary
identifications because in a polyhedral cubic map every meeting of
distinct faces entails a shared edge.

Euler gives P=6+R, B≤R, H≥N/2−5−2R. At most 15+6R hexagons have at
most four hexagon neighbors: each requires at least two incidences to
nonhexagons, of which there are at most 5P+6B+R≤30+12R. If there is
an essential triangle C, all vertices on other essential triangles lie
in N[C], as essential curves in the projective plane intersect. This
closed neighborhood has at most 9+R vertices: there are at most 12+R
edge attachments outside C, and the two facial sides of each of its
three edges give at least six repeated attachments. For the latter
count, a vertex with r=1,2,3 neighbors on C is the third vertex of at
most r−1 of these triangles: when r=3 its cyclic link has length at
least five and does not contain a cycle of length three. If there is no
essential triangle, take this exceptional set empty. In either case at
most 9+R hexagons are lost to the essential-triangle exclusion.

Finally, at most 3q hexagonal faces meet X because each cubic vertex
meets three faces. Exclude these hexagon centers and their hexagonal
neighbors, at most 21q centers in all. Any remaining center with five
hexagon neighbors and no essential triangle has a four-hexagon
patch disjoint from X: every constituent face is a hexagon at dual
distance at most one from the center. The eligible centers therefore
number at least (N−58−18R−42q)/2.

## Disjoint greedy selection

Choose an eligible center and one of its four-face disk patches.
In the graph induced by dual hexagonal faces, discard every eligible
center within distance two of any of those four faces. The patch has
four internal edges, so it has at most 4·6−2·4=16 edges to the outer
hexagon layer. Its first outer layer has at most 16 vertices, its
second at most 16·5: each first-layer hexagon has a predecessor in the
patch. Thus each selection discards at most 4+16+80=100 eligible
centers.

A later patch cannot contain a face equal or adjacent to a face of an
earlier patch, because each constituent face of that later patch is
at distance at most one from its center. In the primal map, if two
faces intersect even at a vertex then they share an edge. It follows
that these patches, and in particular their simple 16-cycle boundaries,
are vertex-disjoint. Taking the ceiling of the initial lower bound
divided by 100 gives the result. Topology is a written proof, not
Lean. Run `python3 check.py` for the independent finite arithmetic.
