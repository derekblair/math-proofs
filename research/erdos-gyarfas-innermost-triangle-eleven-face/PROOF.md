# Innermost triangles and clean duals through face length eleven

Let G be a finite connected simple cubic graph polyhedrally cellularly embedded in a connected closed surface, with facial lengths between five and eleven. If G has none of C8, C16 and C32, every nonfacial dual triangle is essential (noncontractible). If the dual has no nonfacial triangle and the surface has positive Euler characteristic, one of these three cycle lengths occurs. This does not settle all projective maps with facial lengths through eleven.

## Three exact local implications

Absence of C8 rules out 8-faces. Consider the clean wheels of the [embedded wheel proof](../erdos-gyarfas-clean-dual-wheels/PROOF.md) over the alphabet 5,6,7,9,10,11. Its literal boundary constructions depend on face simplicity, cubic corners and polyhedrality, and still apply at these lengths. In each wheel test the center with each subset of its mates and every nonempty proper arc of mates alone; each of these boundaries is simple. Two independent C++ checkers establish the following.
1. A clean vertex of degree other than six (including a clean pentagon) cannot have a pentagonal mate.
2. A clean hexagon with a pentagonal mate has a ten-face mate and at most two pentagonal mates.
3. A clean ten-face cannot have a hexagonal mate.

The first checker exhausts rotational necklaces, weighting each by its period. For degrees 5,6,7,9,10,11 the surviving literal word counts are 148,545,128,515,123,2324. The second independently fixes a potentially forbidden witness neighbor at index zero (legitimate by rotating the suspect any time it has that neighbor), walks all remaining literal words by an odometer, and computes subset lengths by a separate recurrence. None of the 82,352,966 candidates across the seven forbidden-profile families survives. The five-neighbor test at degree six rejects precisely the words that violate implication 2; the other six families test implications 1 and 3.

In particular, a clean hexagon which has a pentagonal mate must have a **dirty** ten-face mate, since a clean ten-face cannot be its mate. Here, a dirty vertex is one belonging to a nonfacial dual triangle. This argument does not assert that all ten-faces are dirty: appropriate clean ten- and eleven-faces do have surviving wheel words.

## Triangular disk

If a contractible nonfacial dual triangle exists, choose a minimal disk it bounds. As in the [previous innermost proof](../erdos-gyarfas-projective-innermost-triangle/PROOF.md), every interior vertex is clean in the entire map: a triangle through the interior cannot use a vertex strictly outside and the only edge between two distinct boundary vertices is their side of the boundary triangle. A nonfacial triangle through an interior vertex would bound a strictly smaller disk. The three boundary vertices each have an inner neighbor, by considering the inner simplicial face incident to a boundary edge.

Let E be the number of edges between the three boundary vertices and the interior, P0 the number of interior pentagons with all-six mates and P1 the remaining interior pentagons. The boundary contributes 6−E to the triangular disk curvature formula, and every interior vertex other than a pentagon has degree at least six. Hence E≤P0+P1. By implication 1 each P1 needs a dirty non-six mate, which must lie on the boundary. This supplies at least P1 distinct boundary-interior edges.

If no vertex on the boundary has degree ten, P0=0. Indeed a P0 needs an interior hexagon (there are only three boundary vertices), which itself needs a dirty ten-face mate. A dirty mate of an interior vertex could only be on the boundary, contradiction. Thus P1=E.

If a boundary vertex has degree ten, each P0 needs at least three interior hexagons, because it has at most two boundary hexagon mates. Let H count the interior hexagons which meet a P0. Each H meets at most two pentagons and at least one dirty ten-face, which lies on the boundary. Therefore 3P0≤2H, and P1+H≤E by counting different boundary-interior edges at their distinct interior endpoints. Together with E≤P0+P1 these give P0=H=0 and P1=E.

In both cases P1=E and every P1 has at least one boundary neighbor, so every internal endpoint of a boundary-interior edge is a P1 with exactly one such edge. But the inner face along any boundary edge has an interior third vertex adjacent to both its distinct endpoints. This contradicts the one-neighbor equality. No contractible nonfacial dual triangle exists.

## Entirely clean maps

If every dual vertex is clean, a pentagon can have only hexagonal mates (implication 1 and reciprocity). Any one of its hexagonal mates would require a dirty ten-face, impossible. Thus all dual degrees are at least six, which in a triangulated closed surface gives 6χ=Σ(6−degree)≤0. This contradicts positive Euler characteristic, so one of the target cycle lengths must occur under cleanliness.

Run sh replay.sh with C++20 and Lean 4.27 and the pinned Mathlib in the preceding packets. Ordinary Lean checks the scalar packing and charge, not the written graph/topology interface or the external finite census. No priority claim.
