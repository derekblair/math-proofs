# Second ID62 suffix u3 state: exact nine-edge repairs and static sizing

Only the second verified suffix u3 mask of marker 62, not
the already excluded first u2 state or the remaining masks.
The exact positive source is marker-62 suffix decoder
archive SHA256 874175cdc581b25c64c6b3a0f5c96d1f35761b37531bcfbfaa505e052c1c9051,
on #293 f8d587056a1b101227dcdf1c381fcfdd45ac77fd. Lower/upper
sets and crossing are read from the second u3 positive input
in its literal order. The fixed-repair calculation verifies
the complete full-square coboundary, not just facet attributes.

A repair is an edge set whose square coboundary equals the
given 41-defect set. Write Z for the vertices carrying a
vertical repair edge, H0 and H1 for facet edges; then
H0 XOR H1=C XOR δZ, so |Z|+|C XOR δZ| must be <=9.
For 3<=|Z|<=9, the exact recursive maximum internal-edge
bound (split one axis, cross matching at most the smaller
facet size) gives cut lower bounds 17,20,25,28,31,32,37,
strictly exceeding 18−|Z|. This is impossible since |C|=9.
Exhaust all 8,257 candidates with |Z|<=2, retaining only
∅,{24},{1,24}. Assign each horizontal XOR edge to either
facet and all possible common edges within the remaining
budget, at most one for these Z. Exactly two repairs,
both size nine. Their literal square checks (all 1,792
squares each) match the full given defect mask.

Normalize each fixed repair and transform the full mask
along the same literal cube map, verifying its coface mask
again. Index1 is preferable by current static sizing:
connected visible10/10 induced edges, halo47, exterior85,
256 gauges pass the necessary touched-square local 2SAT;
degree-plus-gauge upper bound 205,039,979. Index0 has
visible11/12, halo48, exterior84, 512 gauges, cap
1,061,077,365. These are count bounds, not a complete field
or a feasibility claim. Replay reuses the earlier exact
fixed repair and 2SAT algorithms from canonical u2 sizing
archive SHA256 d420b10b3bb534809e4e0dc086795d5691bbd755356c90ec0cd8acff30287099.

No large field generation, terminal model, other repair
scope, other positive parity mask, or unrestricted Q8
exclusion was attempted.
