# Proper pentagon–hexagon intersections are automatic

Let G be a finite simple cubic graph cellularly embedded in a closed surface. Suppose every facial boundary is a simple cycle, ordinary girth is at least five, and G has no C8. Then two distinct faces of lengths 5 or 6 intersect in at most a single common edge (or are disjoint). There is no orientability, edge-width or proper-intersection assumption.

At any common vertex of two face cycles, their two sets of incident edges are each of size two in a set of three, so at least one edge is common. They cannot have both edges common at such a vertex. In a topological disk around a cubic vertex a fixed unordered pair of incident edges bounds exactly one corner sector, and exactly one facial corner occupies that sector. Distinct faces therefore cannot use the same such wedge. It follows that the common edges are a matching and the common vertices are exactly its endpoints. This argument works on nonorientable surfaces since the vertex disk is local.

If the matching has at least two edges, its size is two or three.

* Size three forces both faces to have length six, all of their six vertices common, and their union to be a simple cubic graph on six vertices. It has eighteen unordered two-edge wedges (three per center) and only fifteen possible unordered pairs of end vertices, so two distinct centers have the same endpoint pair. These four distinct vertices give a C4.
* With size two label their disjoint common edges 01 and 23. Removing the interiors of these edges from a face cycle leaves two paths, each connecting one endpoint of 01 to one endpoint of 23. All four path interiors are mutually disjoint, because no other common vertices exist. If both faces use the same pairing, pair paths with matching ends; their unions give two disjoint simple cycles of total length equal to the sum of the two face lengths minus four, at most eight. This contradicts girth at least five. If they use opposite pairings, the four paths together with 01 and 23 form a subdivision of K4. In the 5/5 or 5/6 or 6/5 cases the total edge length of this subdivision is at most nine. Its four triangle cycles have total length twice that, at most eighteen, since every K4 edge belongs to exactly two triangles. One is of length at most four, again impossible. In the 6/6 case the four paths themselves, omitting 01 and 23, form one simple cycle of length 6+6−4=8, impossible.

Thus at most one common edge was possible; the description of common vertices proves the claim.

## Consequences

For a finite connected simple cubic cellular map with simple facial boundaries of arbitrary lengths and ordinary girth at least five, either it has C8 or the 5/6 intersection hypothesis of the earlier opposite-hex and small-face results follows automatically. In particular either it has C8 or C16, or

    n ≤ 56 max(0,−χ) + 14 P_dirty + 11 P_clean
      ≤ 56 max(0,−χ) + 14 f₅,

where P_clean are pentagons all of whose neighboring faces are hexagons and P_dirty are the other pentagons. No facial triangle or square exists by ordinary girth. Therefore all 5/6-only cellular maps of ordinary girth at least five and simple facial boundaries contain C8 or C16 without a polyhedral embedding hypothesis. The quantitative conclusion uses the previously checked small-face atlas, not a newly formalized graph theorem.

## Exact checks

Run python3 verify.py. It constructs each of the 42 valid weighted path unions for two common edges (both pairings, all unit-to-three-edge branch lengths), rejects nonsimple duplicate edges, and enumerates actual simple cycle lengths. It independently enumerates all 70 labelled simple cubic graphs on six vertices and checks C4 in each. Run lean FacialIntersections.lean under ordinary Lean 4.27 for the wedge overlap and separate length/count deductions. The proof invoking facial wedges and graph realization is written, not Lean-formalized. No absolute priority claim. Relevant baseline: Heckman–Krakovski https://doi.org/10.37236/3252, local face-cluster arguments on the plane, and earlier opposite-hex/small-face atlas.
