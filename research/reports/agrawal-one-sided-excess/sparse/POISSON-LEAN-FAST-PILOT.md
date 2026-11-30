# Binary fixed-point Poisson checker pilot

`bash verify-poisson-fast-pilot.sh lean -j1 --stdin` assembles the 444068-byte stream (SHA-256 `456a8ed14ee5754df5620716cef231041aad7c680ff5a389ccbc9292cc8db4d0`). It exited 0 on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Lean checks the faster binary grid in both directions, exact Stirling-mode and small-count mode envelopes, the four continuous rectangle corners, and a generic sum over a contiguous count partition. The 12 numerical chunk formulas for q in [1/64,1/32] at remaining rate 1/169 re-evaluate 377 count blocks through count 65536 using `decide +kernel`; they depend only on propext.

This is a numerical replay pilot, not a closed rectangle theorem: the row-specific modes, partition, and computed caps are not yet connected to the signed real sum in this file. The full IV.2 remains unverified in Lean.
