# Small-face clusters and short dyadic cycles

Let a finite connected simple cubic graph be cellularly embedded in a connected closed surface, with all facial boundaries simple cycles and every pair of distinct faces of length 3, 5, or 6 intersecting in at most one vertex or one common edge. A polyhedral map satisfies this condition, including on nonorientable surfaces. Four-faces themselves supply a C4.

The following consequences hold.
1. If all faces have length in {3,5,6}, the graph has C4, C8 or C16, independently of order and width. In particular this covers all proper pentagon–hexagon maps, including fullerene maps. Euler forces nonnegative Euler characteristic for this face-restricted class.
2. Suppose there are no triangular faces. In the absence of C4, C8 and C16, let P_c be the number of pentagons surrounded entirely by hexagons, P_d the other pentagons, and c=max(0,−χ). Then **n≤56c+14P_d+11P_c≤56c+14f₅**. In particular this strengthens the previous coefficient 16 in this proper-intersection scope. The assumption is absence of triangular faces, not of all triangles.
3. More generally, under absence of C4, C8, C16, every pentagon is at dual distance at most two from a face of length at least seven; every triangular face is at dual distance at most four from such a face.

## Exact local atlas

If two facial triangles share an edge, their remaining paths give a simple C4. For adjacent pentagons the same construction gives a simple C8. The proper-intersection condition is essential for both arguments. At a corner of a cubic facial cycle the two exterior faces meet along the third incident edge, and proper intersection allows no further shared vertices for that pair. Distinct center edges have distinct adjacent faces by the same condition. Thus a center and its first two adjoining petals have their initial unique labeled union; any additional petal face can be written with its two glued endpoints first and last and every interior slot filled by a distinct old vertex or a fresh vertex. The only old vertices forbidden in an interior slot are those of the parent face, since the parent and the new face already share the designated edge. No surface orientability, edge-width or planarity assumption is used, and possible additional overlaps with other existing faces are exhaustively included.

The two scripts construct all such completions, keep union maximum degree ≤3, pairwise proper intersections, at most two faces per edge, and at most one facial use of each vertex wedge. Wedges are valid necessary constraints at a cubic vertex regardless of orientation. Each kept finite graph is checked for literal simple C4, C8 and C16. Boundary edges of a selected union with one facial use necessarily have a distinct other adjacent face not yet selected. If that face has the tested length, it is accounted for with complete old/fresh identifications. No assumption that surviving partial charts are realizable surfaces is needed.

### Pentagon surrounded by hexagons

For a pentagon with all five neighbors hexagonal, start with

    [0,1,4,5,2], [0,2,7,8,9,3], [0,3,10,11,12,1].

Adjoin successive hexagons across center edges (1,4), (4,5), (5,2). Among charts not yet yielding a tested dyadic, the successive extension censuses (admissible, surviving) are (9,1), (15,1), (5,1). The surviving five-petal flower has fifteen boundary edges, three on each hexagonal petal. Index each petal cyclically from its side shared with the pentagon, so these edges have offsets 2,3,4. Across *each* boundary edge, the admissible/surviving extension counts are:

    boundary offset    outer length 3   outer length 5   outer length 6
       2 or 4                1/0             7/0              17/0
          3                   1/0            23/0              85/1

Thus every one of the ten offset-2/4 sides has a long other face (in a graph with no C4, C8, C16), and no triangular face can lie across any of the fifteen boundary edges.

### Triangle whose neighbors are short or hexagonal

No adjacent triangle or square is allowed, so if the three neighbors are of length at most six their lengths are 5 or 6. Their sorted lengths describe all possibilities, since the triangle's dihedral symmetry permutes the three sides arbitrarily. The first two petals are started at one corner as before. The only permissible completion of the third petal in each type has no tested dyadic precisely in type 666 (counts for 555/556/566/666 are 1/0, 1/0, 1/0, 1/1). That 666 flower has nine exterior edges. On each, all triangular completions are closed (1 admissible, 0 surviving).

## Deductions

In an all-{3,5,6} map with no tested dyadic, the triangle atlas excludes adjacency of a triangle to a pentagon; same-length triangle and pentagon adjacencies have already been excluded. Every pentagon would therefore be surrounded by hexagons and contradict its ten forced long exterior sectors. If a triangle remains, it has the unique 666 flower and every exterior neighbor must be hexagonal by the final triangular-extension test. Each of its petal hexagons then has exactly one nonhexagonal neighbor side, the center. The opposite-corner hexagon theorem in the accompanying foundation forces a dyadic (one bad side leaves one of the three opposite-corner patterns). If there are neither triangles nor pentagons, the same opposite-corner theorem applies directly.

For the inequality assume there are no triangular faces. Write h=f₆ and I=Σ_bad ℓ for the total count of side incidences of all nonhexagons. Each hexagon has at least two nonhexagon neighbors by the opposite-corner result. Moreover a hexagon with a clean pentagon on one side has at least three bad sides: the pentagon and the long faces at offsets 2,4. Two clean pentagons on one hexagon cannot lie on adjacent sides (they would meet across the third edge at that cubic corner and give C8) or at distance two (one would force the other's side long). Thus if two occur, they are opposite, there are at most two, and their two sets of three bad sides are disjoint. The surplus above two bad sides is therefore at least the number of adjacent clean pentagons. Summing over all hexagons, the number of hexagon–nonhexagon adjacencies is at least 2h+5P_c. Each dirty pentagon has a long neighbor (no triangles, no squares and no pent–pent adjacency); distinct dirty pentagons contribute distinct pentagon–long edges. Such an edge consumes two incidences of I and neither is a hexagon–nonhexagon adjacency. Consequently 2h+5P_c≤I−2P_d. Substitute into the same Euler calculation as the foundation: n≤Σ_bad(ℓ+2)−2χ−2P_d−5P_c≤56c+14P_d+11P_c. These are not asserted optimal constants.

For the short-face-distance claims, a pentagon not touching a long face either sees a triangle (which must see a long face by its first atlas), or sees all hexagons and has long faces at distance two. For a triangle with no adjacent long face its unique flower is 666. If all the nine exterior neighboring face sides are hexagonal, the opposite-corner lemma forces a dyadic. So one outer side meets a long face or a pentagon (the atlas excludes triangles, and squares are already excluded); the latter is within distance two, and hence reaches a long face within two further steps by the pentagon assertion. This argument gives distance four, not three in general.

## Prior and verification

Li–Zhang, https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-XLS4BFMW/503c8ef8-dc0b-41d6-b2e3-380a2a391364/PDF, already study the C8 from adjacent fullerene pentagons, including a matching-theoretic strengthening. Heckman–Krakovski https://doi.org/10.37236/3252 already prove the planar 3-connected cubic EG theorem via local face clusters, with a power-of-two bound 128. Alspach https://arxiv.org/abs/2007.05133 already treats all-hex toroidal spectra. This packet supplies explicit atlas proofs for the exact local statements and quantitative surface consequence, not a priority claim for fullerene cycles, nor a full EG proof. Euler restricts the all-short-face family to nonnegative characteristic; the mixed long-face inequalities and distance rules are genuine arbitrary-surface statements.

Run python3 verify_small_faces.py and node independent_small_faces.js for independent enumeration. Their different vertex canonicalization and cycle logic are the slot-distinct/set adjacency and restricted-growth/bitmask models respectively. Also run python3 verify_opposite.py and node independent_opposite.js for the earlier foundation. No Lean proof of these graph assertions is claimed.
