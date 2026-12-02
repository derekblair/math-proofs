# Arbitrary induced facial paths and three long B0 bridge exclusions

For a CubicFaceSystem, an induced attachment order gives a genuine exposed patch with arbitrary facial lengths and marks. For any nonempty simple induced dual path, Lean constructs a simple graph cycle whose exact perimeter is the sum of facial lengths minus twice the number of interfaces. Its vertex set is exactly the distinct union of all facial vertices, and its mark count is exactly the number of marked vertices in that union, even with arbitrary repeated facial mark occurrences. The general induced_face_path_lift theorem realizes every integer in the resulting lift interval in the actual truncated graph.

The explicit LongB0Bridge shape is an induced five-face path N3–B0–B0–B0–z. If z is B0, the boundary is 29 with three marks. If z is P0/P1, its perimeter is 27 with three/four marks. If z is H0, the boundary is 28 with three marks. The endpoints cannot share a marked vertex, since that would imply a dual chord via the cubic local-star theorem, and the other three faces are unmarked. Each of the named actual cycle boundaries is proved, and LongB0Bridge.lift32 constructs a simple cycle of length 32 in each valid triangle truncation.

These are conditional exclusions for those exact induced patterns, not a proof every bridge admits such a pattern, not a topology extraction or a resolution of the Erdős–Gyárfás conjecture.

Replay with Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, and earlier modules compiled through HeptagonTree. With these on LEAN_PATH run lean -o LongB0Bridge.olean LongB0Bridge.lean; lean AuditLongBridge.lean. COLD.log is the fresh host compile followed by an independent import. Only the three standard axioms, no warnings and no sorryAx.
