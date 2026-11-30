# Real-valued compact angular guard, checked in Lean

`AgrawalIV1.JointCover.compact_guard` proves the original real-valued
large-tilt guard is strictly below 2 for n ≥ 2, 0 < a ≤ 1/6,
0 < p < 1, and max(Tβ,T(π/2−β)) ≤ 3, where T=√(an) and β=arcsin √p.

The proof connects the finite rectangle certificate to the real
quantities. Each of the nine cached rational coefficients is verified
against its defining polynomial integral. Directed root, mesh, endpoint
and local kernel inequalities are assembled on every accepted leaf.
The checker covers the sorted triangle including its edges, with exact
reflection in p covering the other ordering. The result does not assume
an external certificate or a black-box bound.

Replay with both the pinned angular base Git commit and Mathlib present:

    bash VerifyJointCompact.sh /path/to/math-proofs lean -j1 --stdin

Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
checked the stitched source with SHA-256
`c3f496a058b68162a2cb23aa5e85ae9e87fc3e221ef52ea55b38fb580369a696`.
Only propext, Classical.choice and Quot.sound occur in the theorem.

The finite-to-integral reduction is verified separately. The unbounded
large-tilt tail and the sparse middle certificates remain to be
assembled for an end-to-end proof of Agrawal IV.1.
