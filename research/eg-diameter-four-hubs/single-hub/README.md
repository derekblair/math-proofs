# Full diameter-four single-hub theorem

Let G be a finite connected simple graph of diameter at most four with exactly one vertex of degree greater than three and all other vertices cubic. Then G contains a simple cycle of power-of-two length. If its order exceeds 40, it contains C4 or C8. Triangles are allowed.

* RADIUS-THREE.md gives an elementary written proof of C4 or C8 whenever the hub has eccentricity at most three, with no bound on ambient diameter.
* PROOF.md gives the eccentricity-four branch; above order 40 this uses a written reconstruction, exact C++ replay of the 4,904 remaining cases, and structural proofs at orders 45 and 46. Orders at most 40 invoke the primary prior theorem (not packaged).
* Deficit.lean and RimSaturation.lean kernel-check counting and saturation lemmas with standard axioms only; the complete graph theorem is not formalized in Lean.

Run `bash replay.sh`: verifies manifest, checks Lean arithmetic with Lean 4.27, compiles C++17 and checks all five expected exact logs. If the pinned built Mathlib is available, it also checks the separate rim-saturation lemma. Set LEAN to the path of the Lean 4.27.0 executable to enable the Lean checks, and optionally MATHLIB_DIR to a compatible built Mathlib checkout. No priority or unrestricted Erdős–Gyárfás claim.
