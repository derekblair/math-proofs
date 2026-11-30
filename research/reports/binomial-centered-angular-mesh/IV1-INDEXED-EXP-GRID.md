# Kernel-checked indexed exponential cache for the IV.1 census

The finite curvature check uses the existing directed exponential only at multiples of eight through 32,768. Lean verifies that the balanced cache agrees exactly with the original, outward-rounded 40-bit exponential at **every one of the 4,097 indices**. The top lookup is a tree over 33 blocks. Each block is itself a balanced tree, so the lookup requires only logarithmically many branch tests rather than re-evaluating the 16-step binary power.

Replay `lake env lean IV1IndexedExpGrid.lean` with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The exact 125,415-byte source SHA-256 is `489844ed032a9b77e91e34019719c3b21a0017a9bd51b4ac8a88191840772e1a`; replay exited 0. `AgrawalIV1.iv1ExpGrid_get` uses only `propext` and `Quot.sound`.

No complete-census speedup or Lean proof of IV.1 is claimed here. The next step is to replace only the repeated exponential lookup in the finite checker and prove that the cached route gives the same result as the existing route. The full-census replay was interrupted before an unrestricted verification result was captured.
