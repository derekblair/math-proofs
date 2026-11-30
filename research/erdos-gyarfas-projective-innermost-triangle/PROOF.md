# No cyclic-connectivity requirement for projective maps with faces of lengths 5–7

Let G be any finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, with every face of length 5, 6 or 7. Then G contains a simple cycle of length **4, 8, 16 or 32**. No cyclic-connectivity, ordinary girth, or width condition is required beyond the stated embedding and facial lengths.

If a map in this family contains neither C8 nor C16, then it has at most 46 vertices and primal edge-width at most 8. The external ingredient for the residual is the established cubic order-through-48 computation; the new reduction to that order is separate.

## Innermost triangles remove the old connectivity hypothesis

Work in the simple embedded simplicial dual described in the [essential-triangle proof](../erdos-gyarfas-projective-essential-triangles/PROOF.md). Assume there is no C8 or C16. The [clean wheel proof](../erdos-gyarfas-clean-dual-wheels/PROOF.md) for this facial range uses only the simple cycles of length at least five bounding the faces, the polyhedral intersection condition, and the cubic wedges, not a bound on the graph's ordinary girth. In particular, a clean degree-six dual vertex would give C8 or C16, and a clean degree-five dual vertex has five distinct degree-six dual neighbors.

Suppose the dual has a contractible nonfacial triangle. Among the closed disks bounded by such triangles, choose one D minimal by inclusion. Triangulation makes D a union of simplices. Every triangle through an interior vertex is contained in D: the edges incident to that vertex cannot cross the boundary; if the third edge joins two boundary vertices, their unique dual edge is one of the three edges of the boundary triangle and hence lies in D. Any other third edge has at least one interior endpoint, so also lies in D. Such a triangle is contractible and, if it is nonfacial, the disk it bounds is strictly contained in D. This contradicts minimality. Thus every interior dual vertex is clean in the entire map.

Consequently no interior vertex has degree six. If one had degree five, its five distinct degree-six neighbors would all be on the three boundary vertices, impossible. So the interior vertices all have degree seven. Their degrees inside D are their full degrees. Each of the three boundary vertices has degree at least three within D: the inside incident face along either of its boundary edges has an interior third vertex, since the boundary triangle is not a face.

For a triangulated disk with triangular boundary, Euler's formula, the triangle side count and the degree sum give

    Σ_interior (6−degree) + Σ_boundary (4−degree_in_D) = 6.

Indeed with i interior vertices, e edges and f triangle faces, i+3−e+f=1 and 3f=2e−3. Hence 6i+12−2e=6. Here the left side is at most zero plus three, a contradiction. There can be no contractible nonfacial dual triangle.

## All remaining steps need no graph connectivity assumption

The remaining nonfacial dual triangles are essential. In the projective plane any two meet, and the six-face neighbor-slot discount, charge and short edge-walk arguments of the [previous proof](../erdos-gyarfas-projective-essential-triangles/PROOF.md), Sections 2–3, apply unchanged. They use no cyclic-connectivity hypothesis after essentiality. They yield n≤46 and edge-width≤8.

If there is already a C4, the asserted dyadic cycle is immediate. In the absence of a C4, [the established cubic bound](https://arxiv.org/abs/2609.28594), Theorem 5.1(3), gives C32 when C8 and C16 are also absent, since 64 is larger than n. Thus without assuming graph girth, the conclusion proved here is the four-length set 4, 8, 16, 32. The new n and width constraints under absence of C8/C16 do not depend on the extra C4 test.

## Related simplification for faces through nine

The same innermost disk argument shows that a polyhedral cubic map of ordinary girth at least five and maximum facial length nine, on a closed surface, has no contractible nonfacial dual triangle if it has no C8, C16 or C32. Apply the [length-nine clean-wheel census](../erdos-gyarfas-clean-nine-wheel/PROOF.md) to the interior clean vertices. A clean pentagon of type 66666 needs five distinct dirty hexagonal mates. Either other clean pentagon type needs at least two dirty heptagonal and two dirty enneagonal mates, which are four distinct vertices. In either case they must all fit on the three boundary vertices, impossible. Therefore all interior degrees are at least six, enough for the same disk curvature contradiction. This consequence does not give all dyadic cycles in arbitrary projective maps with faces of length nine.

Run sh replay.sh with Lean 4.27 and the same pinned Mathlib as in the predecessor. Ordinary Lean checks the disk curvature equation, boundary and interior degree contradiction, and the finite neighbor-cardinality arithmetic. The simplicial disk and graph lifting are in the written proof; the external SAT bound was not rerun or formalized. No priority claim. This does not settle the general Erdős–Gyárfás conjecture or the full projective-plane question.
