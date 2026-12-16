# Dyadic cycles when at most three vertices lie outside facial triangles

**Theorem.** A finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane contains a simple cycle of length 4, 8, or 16 if at most three vertices lie outside its facial triangles. Arbitrarily many facial triangles and arbitrarily long other faces are allowed.

Assume there is no such cycle. By the [facial-triangle contraction lemma in PR #169](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md), facial triangles are vertex-disjoint, and contracting them gives a simple cubic polyhedral projective-plane map \(H\). Mark their images. There are at most three unmarked vertices in \(H\). A simple cycle of length \(l\) with \(k\) marks lifts to every original cycle length in \([l+k,l+2k]\), by independently using one or two internal triangle edges.

## Restrictions on the quotient

A triangle of \(H\) must have one or three unmarked vertices. A square or heptagon must contain all three. A pentagon contains at most one unmarked vertex. A hexagon contains at least two. An 8-cycle is impossible, since even with three unmarked vertices its lift interval contains 16. Each of these statements applies to an actual simple cycle, including a face boundary. Every quotient facial triangle has at least one mark, because a face with no marks had the same boundary length before contraction and all original facial triangles were contracted. Thus each quotient facial triangle is mixed, with exactly one unmarked vertex. [Weighted-core proof in PR #169](https://github.com/derekblair/math-proofs/blob/611f69cfb3a6aee390e257acb7bc99306fb0739a/research/erdos-gyarfas-projective-weighted-core/PROOF.md)

In the polyhedral cubic map, faces sharing a vertex share an edge, and a pair of adjacent faces shares exactly one edge. Their union has a simple boundary of length equal to the sum of their facial lengths minus two. Consequently no two pentagons are adjacent. Two facial triangles of \(H\) that meet must share an edge, and their union would have a 4-cycle with at least two marks, lifting to length 8. Thus the facial triangles are disjoint, and there are at most three.

Write \(T,Q,B,S,P\) for the numbers of facial triangles, squares, hexagons, heptagons, and pentagons. Other faces have length at least nine.

- A square and a heptagon are each unique if present, because each uses all three unmarked vertices and distinct faces share at most two vertices. A square excludes a heptagon for the same reason. A square excludes a triangle since their union would be a pentagon with all three unmarked vertices. It excludes a hexagon since their union would be an 8-cycle. In both cases the faces must meet at an unmarked vertex.
- A heptagon excludes any triangle because their union would be an 8-cycle. With a heptagon, each hexagon meets it in a unique edge joining two unmarked vertices. At most three such edges are available.
- At most four hexagons can occur, by counting their at least two unmarked incidences each against the at most nine incidences at unmarked vertices. If a hexagon uses exactly two unmarked vertices, it excludes any mixed triangle through either of them. Their union would be a 7-cycle with exactly two unmarked vertices, which lifts to 16. If a hexagon uses all three unmarked vertices, it excludes two distinct mixed triangles, whose simultaneous attachment would form an 8-cycle. The triangles are disjoint, so they attach to different disjoint edges with no further intersection. Therefore \(B>0\) implies \(T\le1\).
- If \(B>0\) and the unique triangle is mixed, any hexagon with two unmarked vertices must use the other unmarked pair. At most two faces can contain that pair, and an all-three hexagon, if present, also uses one of those incidences. Hence \(B\le2\).
- If \(T=3\), all three triangles are mixed, each containing a distinct unmarked vertex. A pentagon incident with an unmarked vertex would therefore be adjacent to its triangle and give a 6-cycle with just one unmarked vertex, lifting to 16. Every pentagon is consequently fully marked. Even a fully marked pentagon adjacent to a triangle would give the same forbidden 6-cycle. So there are no pentagon–triangle adjacencies in this case.

## Euler and incidence count

Euler's identity and cubicity give \(\sum_f(6-|f|)=6\) and \(|V(H)|=2(|F(H)|-1)\). If the multiset of lengths of the faces of order at least nine is \(D\), then
\[
P=6-3T-2Q+S+\sum_{d\in D}(d-6).
\]
Because pentagons are pairwise nonadjacent, each of their five edge incidences is paid for by a nonpentagon face. Thus \(5P\le 3T+4Q+6B+7S+\sum_{d\in D}d\), with the term \(3T\) omitted when \(T=3\).

For \(T\le2\), this gives the nonnegative cost budget
\[
\sum_{d\in D}(4d-30)\le 18T+14Q+6B+2S-30.
\]
For \(T=3\) replace \(18T\) by \(15T\). All long faces cost at least six.

If a square is present, the budget is negative. If a heptagon is present, \(T=Q=0\), \(B\le3\), and the budget is again negative. If a hexagon is present with \(T=0\), \(B\le4\) still gives a negative budget. With \(T=1\), the only nonnegative case is \(B=2\) with budget zero. There are then three pentagons and six faces in total. A hexagon requires six distinct neighboring faces by polyhedrality, which is impossible with only five other faces.

With only triangles, pentagons and long faces, \(T\le1\) is impossible by the budget. For \(T=2\) the budget is six. With no long face there are no pentagons, giving a two-vertex cubic graph, which cannot be simple. With one 9-face there are six faces, so it has too few possible neighbors. For \(T=3\) the budget is 15. The only possible nonempty long lists are one face of length 9, 10, or 11, or two faces of length 9. A single long face of length \(d\) gives \(d-5\) total faces. Two 9-faces give eight total faces. Both cases give too few neighboring faces. An empty list gives negative \(P\). This exhausts the cases.

## A bound for any number of unmarked vertices

Let \(\chi\) be the Euler characteristic of any closed surface and \(u\) the number of unmarked quotient vertices. Under the same cubic polyhedral and no-\(C_4,C_8,C_{16}\) assumptions, the contraction and lifting apply. Call a quotient face clean if all its vertices are marked. A clean face has length five or at least nine, and clean pentagons are pairwise nonadjacent. There are at most \(3u\) other faces. If \(D'\) is their count, using the same incidence inequality on clean pentagons gives the total \(\sum(4d-30)\le-30\chi\) over all faces other than clean pentagons. For a clean long face \(d-5\le(2/3)(4d-30)\). For another face \(d\ge3\), adding 10 on the right suffices. Euler therefore gives \(|V(H)|\le20D'-30\chi\le60u-30\chi\), and the original cubic graph has at most \(178u-90\chi\) vertices. In particular, for \(u=0\) the result holds on every closed surface of nonnegative Euler characteristic, including the torus and Klein bottle. The sharper projective result above treats \(u\le3\) without a cubic graph census.

The replay at `node check.js` verifies the lifting arithmetic and the final eight quotient count profiles. The graph and surface arguments are written. `SurfaceBudget.lean` verifies the general-surface sum and order inequalities from their arithmetic inputs, not the topology or all eight projective cases. No graph census is used.
