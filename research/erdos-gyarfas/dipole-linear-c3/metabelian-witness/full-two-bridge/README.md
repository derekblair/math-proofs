# A dyadic cycle in the full two-bridge double-commuting graph

Run `bash replay.sh` on Lean 4.27.0 with compiled Mathlib at
a3a10db0e9d66acbebf76c5e6a135066525ac900. This is a standalone closure
of 15 local Lean sources, independent of any other local proof kit.
The replay checks the source manifest, exact controls and generated
source re-emission before calling the ordinary Lean kernel.

`OrderTwoFullSlits.full_double_commuting_dyadic` is the full theorem:
given a nonempty set with an anchor x and arbitrary permutations
A, B, V, suppose A and B have no fixed points and A commutes both with
B and with VBV⁻¹. Then the actual FullEdge graph has a simple cycle of
length 4, 8 or 16. There is no affine, finiteness, reachability or
assumed dyadic-cycle theorem premise. The result concerns both
bridges in this specific model, not the unrestricted conjecture.

The moving-orbit case checks four exact orientations of the C16
rectangle, with C4/C8 exits for short periods. The preserved-orbit
case checks actual subtype graph restrictions, the inverse-row
coordinate transformation, reflections, all five near-translation
tapes, and the generic far C16. PROOF.md gives the written proof.

An independent exact implementation in `independent-actual-edges.py` reconstructed
the literal two-bridge edges and reproduced separate finite and infinite-coordinate
fixtures (12,144 instances). The reproducible proof is the Lean endpoint above;
these finite fixtures do not replace it.
