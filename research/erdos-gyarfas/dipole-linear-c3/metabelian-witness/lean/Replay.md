# Pure-kernel integer-flow checks for the dipole tapes

Run `lean DipoleFlow.lean` with Lean 4.27.0 (no Mathlib or other imports
outside its core distribution). Every numeric endpoint is proved by
`decide`, not `native_decide`. The file prints its dependency audit
and keeps a sparse signed edge list rather than importing Python tables.

* The four literal tapes have the prescribed lengths and proper
  color seams. All close their signed integer winding and return to
  the initial shore.
* For all same-shore prefix pairs, the L1 winding difference is at
  most four. The abelian 16-tape has no same-shore zero-winding pair.
* For each zero-winding pair and the full tape, the reconstructed
  integer cell chain has exactly the original oriented edge boundary.
  A generic `eqFlow_sound` lemma transfers the support check to any
  integer edge coordinate.
* The 32-tape has zero full flow and exactly 28 same-shore
  zero-winding pairs, of the three expected shapes in counts 22/3/3.
  Both 16-tapes have zero reduced full cell chain for their designated
  sign, with three same-shore zero-winding pairs reducing to unit
  coefficient after (X^2-\varepsilon) reduction.

This verifies the finite certificate only. It does not formalize the
free-metabelian homology-to-group correspondence, construct a cycle
in an arbitrary group's graph, or rule out shorter dyadic cycles in
the free metabelian example.
