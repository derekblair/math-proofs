# End-to-end Lean theorem for the size-nine slit with unequal displacements

The endpoint `AtlasAllActual.odd_image_nine_nonexceptional` constructs
a simple power-of-two cycle of length at least four in the actual
two-row affine slit. Its hypotheses are an odd finite additive
commutative group, an additive automorphism T, two proper offsets
a,b outside im(T−I), image size nine, distinct displacement values,
and a restriction of T to that image that is not minus identity.
No numerical row, tape, basis, lattice, terminal, or ambient
realization assumptions are left.

The theorem normalizes the actual displacement group to ZMod 9 or
ZMod 3 × ZMod 3 by checked additive equivalences, and uses the exact
registered action and two marked image points to find a keyed chart.
All 150 actual charts separately verify that their finite signed
transition recurrences produce every prefix row, all tape membership
and endpoint conditions, and the specific return witness row in the
actual arithmetic payload. The chart uses surjectivity of the actual
displacement map to choose each literal starting coordinate. Its
kernel-checked branch proof then obtains an actual cycle.

The final endpoint `AtlasAllActual.odd_image_nine_unequal` adds the
remaining minus-identity restriction via `NegSlit.lean`. That branch
uses a short literal tape whose possible geometric collisions exclude
at most eight displacement positions; a small same-row cycle handles
its exceptional return. Hence there is no assumption on the restricted
automorphism left, as long as the two displacements differ.

This does not cover the equal-displacement case in the retained slit,
other image orders, or the unrestricted Erdős–Gyárfás conjecture.

Replay with `bash replay.sh /path/to/prepared/mathlib4`, Lean 4.27.0
and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900. The large
arithmetic payload replay is resumable with a fixed `BUILD_DIR`.
All 150 trace modules and the complete endpoint were compiled in the
pinned environment; the endpoint uses only propext, Classical.choice,
and Quot.sound. The published compact script assembles the same
inputs from the sibling checked source packs, regenerating the finite
trace and roster source with exact expected hashes.
