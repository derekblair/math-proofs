# Clean dual wheels force C8 or C16 in 5/6/7 cubic maps

Let G be a connected finite simple cubic graph of ordinary girth at least five, polyhedrally cellularly embedded in a closed surface (either orientability). Here each facial boundary is a simple cycle, and any two different face closures meet in nothing, one vertex or one edge. Suppose each face has length 5, 6 or 7. The dual is simple and its facial boundaries are triangles. Call a primal face **clean** if every triangle through its dual vertex bounds a dual face; otherwise call it dirty. Let D5 and D6 count dirty pentagons and hexagons, n be the number of primal vertices and χ the surface Euler characteristic.

**Theorem.** If G contains neither a simple C8 nor a simple C16, then every hexagon is dirty, every clean pentagon has only hexagon mates, and every clean heptagon has either only hexagon or only heptagon mates. In addition
```
5n + 70χ ≤ 20 D5 + 34 D6.
```
In particular, if T is the total number of nonfacial dual triangles, then `5n+70χ>102T` forces a simple C8 or C16. This works for any sign of χ. If all dual triangles are facial and χ≥0, every such nonempty map has C8 or C16, with no restriction on pentagon–heptagon contact. If all dual triangles are facial and the map has neither cycle, then it is entirely heptagonal; the separate heptagonal consequence applies even for χ<0.

This is a written graph/topology proof with independent exact arithmetic and literal finite graph controls, not an end-to-end Lean development. It does not apply to arbitrary toroidal cubic graphs.

## 1. The actual clean wheel

Let the clean central face be C of length k in {5,6,7}; let F_i be the different neighbors across its successive sides e_i, with indices modulo k and lengths w_i. The F_i are all distinct because a face can share at most one edge with C. At any cubic vertex, the three face wedges are the three unordered pairs of incident edges. Any different two of these wedges have an edge in common, so different faces meeting at a vertex also share an edge there. In particular the faces F_i,F_{i+1} adjacent to the two central edges meeting at the corner share the third edge at that corner. Call that third edge a spoke. If F_i and F_j touch for a nonconsecutive pair, they share an edge and together with C form a dual triangle. That triangle cannot be facial: the two central edges would have to meet at the primal vertex corresponding to the triangular dual face. Cleanliness rules this out. There are no other face overlaps by polyhedrality.

The spoke outside a corner has its other endpoint outside C. If it ended at a second central corner, the same mate pair would occur in both corners, impossible for k≥5 and distinct mates. All of these outside endpoints are distinct. Indeed if two different spokes have a common outside endpoint, four distinct neighbor faces would meet at it unless the spokes were on consecutive corners. In that remaining case the two nonconsecutive extreme neighbors would meet there, also excluded. Each F_i has consecutive edges consisting of its two end spokes and its shared central side between them. They form a simple three-edge path along its boundary. The complementary path in F_i, between the two outside endpoints, has length w_i−3; its interior is disjoint from C and the other mates. Distinct such paths can meet only at the endpoint of their common spoke for consecutive indices.

For any subset S of neighbor indices, the union of C and those F_i is an embedded disk. To see it by attaching faces one at a time, the new face meets the previous union in its central edge together with zero, one, or both endpoint spokes, depending on which neighbors are already attached. This is a consecutive proper path on the new facial boundary, and it lies on the previous disk boundary: every one of its edges previously had exactly one attached face. No other vertices are shared. A disk glued to a disk along one boundary path in each disk is again a disk. This includes the final attachment when all k neighbors are selected. Equivalently the full wheel's outer boundary is the simple concatenation of the complementary paths. Thus the boundary is a genuine simple primal cycle of length
```
k + Σ_{i∈S} (w_i−2) − 2 #{i : i∈S and i+1∈S}.
```
The side correction subtracts both occurrences of each internal neighbor–neighbor edge. For any nonempty proper contiguous arc A in the cyclic neighbor order, the neighbor faces alone also form a disk: in path order each next mate intersects the previous union only in the one shared edge with its predecessor. The endpoints of an arc of length k−1 are nonconsecutive in the full wheel when k≥5. This boundary length is
```
2 + Σ_{i∈A}(w_i−2).
```
No orientation or disk-complement assumption about the ambient surface is involved.

## 2. Exact local census and the global inequality

For each k, evaluate the two formulas for each of the 3^k words in {5,6,7}^k, every subset S, and all k(k−1) arcs A. If neither formula ever gives 8 or 16, the entire raw list of surviving words is
```
k=5: 66666
k=6: none
k=7: 6666666 and 7777777
```
The replay also constructs a literal edge-labeled wheel independently for every input word, takes the symmetric difference of the selected facial edge sets, and checks that all its vertices have degree two, it is connected, and its length is the formula. It checks every subset and proper arc, not just a witness on rejected charts. This is exact finite exhaustion without symmetry reduction or a floating-point step.

Let P,H,L count the three facial lengths. Then P−L=6χ by cubic degree sum and Euler's formula, and n=2(P+H+L−χ)=4P+2H−14χ. Every hexagon is dirty by the census, so H=D6. Each clean pentagon contributes five distinct sides abutting hexagons. There are only 6H hexagon sides, giving 5(P−D5)≤6H. Consequently `5n+70χ=20P+10H≤20D5+34D6`. Every dirty dual vertex is counted in a nonfacial triangle, so the total weighted sum of those incidences bounds the right-hand side above, with 20 per pentagon incidence and 34 per hexagon incidence. Dropping the type data yields at most 102T. In the special case T=0, the census first gives H=0 and then P=0, so only heptagons remain; P−L=6χ forbids a nonempty map when χ≥0.

## 3. An infinite sharp torus family beyond the old density criteria

On the torus take the periodic square grid of dimensions 6 by 6r, r≥1. Triangulate with all diagonals consistently southwest–northeast except squares whose two coordinates are both 0 modulo 3, where the diagonal is flipped. Take the embedded cubic dual. The r=1 case is checked directly: it is a polyhedral cubic map on 72 vertices with 8 pentagons, 20 hexagons, 8 heptagons, 16 pentagon–heptagon edges, no adjacent pentagons, and all dual triangles facial. It has ordinary girth five, no C8, and a simple C16. The displayed grids for all r are cellular covers of this fixed base, so the counts are multiplied by r. Simplicial triangulation ensures the dual face intersections are polyhedral: two vertices of the triangulation sharing a triangle share an edge, and that edge is incident with exactly two distinct triangles. The two corresponding dual faces meet in precisely the edge joining those two triangle centers. No nonadjacent dual faces meet.

In a graph covering, the image of a simple cycle is cyclically nonbacktracking. For length less than twice the base girth, its image must be simple: a repeated vertex would split the walk into two nonempty closed linearly nonbacktracking subwalks, each containing a simple cycle and hence at least the base girth in length. (A shortest positive repeated-vertex segment in a closed linearly nonbacktracking walk proves it contains a cycle.) Thus the covers preserve primal absence of C3, C4 and C8. A facial pentagon always lifts, so the girth stays five. A dual triangle upstairs projects to a genuine dual triangle below, hence bounds a lifted face. Hence the theorem gives C16 on every cover. The base and two additional literal samples are independently checked; the covering argument is written.

This family lies outside the former sufficient antecedents: its disjoint pentagonal face packing has size at least 8r, so 14ν5≥112r>72r=n, and its 20r facial hexagons show 6c6≥120r>n. Also 3L=24r≤25·16r with zero nonfacial triangle budget, so the earlier sparse-interface reverse inequality does not apply. These are comparisons to the stated sufficient criteria, not to every earlier possible method.

## Context and replay

Run `python3 check.py` (standard library only). For broader primary context compare [Heckman–Krakovski's 3-connected planar result](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p7), [Lo–Solomon–Zamfirescu on toroidal spectrum gaps](https://doi.org/10.1016/j.disc.2022.113170), and [Rehwaldt's Nov 26 preprint on planar C32](https://aixiv.science/abs/aixiv.261126.000002). These have different scope from the clean-wheel criterion in nonplanar surfaces; no historical priority claim.
