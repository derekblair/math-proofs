# The remaining H13 orders at maximum degree at most eleven

Let G be K4-free with n≥61, Δ(G)≤11, and H(n)≤13. The #151
inequality follows. If edge-2-colorable against monochromatic
triangles, augment either color with ambient lone edges and take an
independent H(n)-set as in the pinned Palomar proof. Otherwise use its
minimal core F and four-anchor star-or-square assembly.

For n≥62, the original bound |D|≤26 leaves at least 36 vertices.
The completed H≤12 band and R(3,9)=36 give an ambient-free 9-set
inside any 36 residual vertices; adding four anchors gives 13.

For n=61, the corrected n53 proof established two structural facts
not depending on n: the exact star certificate either admits choices
deleting at most 25 vertices or choices retaining a nonisolated
vertex of F; and the cubic square certificate can always retain
four such vertices at the original deletion cost ≤26. The first
alternative leaves at least 36 and is handled above. In the second
leave 35 residual vertices containing an active vertex, and use the
corrected H13≥65 proof's 35-residual lemma, which applies with
ambient Δ≤12, giving an ambient-free 9-set. Glue the four anchors.

This proves the whole Δ≤11 slice across n=61–64. Any remaining
counterexample in those possible H13 orders must have Δ=12 and
must not admit a triangle-monochromatic-free two-edge-coloring.
The argument only reuses proved anchor/residual lemmas and asserted
literature Ramsey bounds; it is not an end-to-end Lean result.

Inputs: [Palomar cfa5945](https://github.com/SanskarX10/palomar-erdos151/commit/cfa594502e74cf63066d29481ed39bee917bff99)
and [pinned source 71e8ad9](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean);
[Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826), Table 14
and cited R(3,9)=36. The completed band and 35-residual references
are the corrected source bundles from this project, not the
withdrawn unique-cone claim.

## Stronger core-supported degree cap

It is enough that the ambient degree cap eleven hold only on the
nonisolated vertices of a selected minimal core F (ambient degree
thirteen or more is already settled by an open neighborhood, so
assume ambient Δ≤12 for the 35-residual step). In the pinned
Twelve.lean, `h12_no_star_weight_bound` uses `hd` only at line
1257 for a leaf x of an F-edge and line 1305 for center b, which
has three F-neighbor leaves. In `h12_square_deletion` it uses
`hd` only at line 2101 at a square anchor, which is F-active.
The other members of the call chain only forward the cap. The
star certificate itself has no maximum-degree premise: its
failure-of-erasure argument at n61 bounds only the center and its
three active leaves. Thus the above proof, including the n61
endpoint, runs unchanged. A possible counterexample therefore
requires at least one ambient-degree-twelve active vertex in
every eligible minimal core.
