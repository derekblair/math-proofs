# Executable sparse-middle census and first kernel batch

Run the Lean proof in the pinned Mathlib environment:

    bash VerifyExecutableCensus.sh lean -j1 --stdin

The exact stitched source SHA256 is
`8857446807eb25bd04fa0a8cc36a5c6ee500965937540e637717535ec20ee269`.
It passed Lean 4.34.1 with Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612 and standard axioms only.

- `normalizeRatio_sound` and `logRatScaled_sound` prove that
  the bit-length normalization and signed shift produce the
  directed log interval of the exact positive rational argument.
- `cellMass_sound` and `cellDev_sound` verify the construction
  of cell bounds, including the lower/upper intensity endpoint
  choice and the exact-zero case when the count is in the box.
- `censusGuard_of_computation` reduces the real guard to executable
  integer rows with the original exponent lattice.
- `expFast40_sound` implements a second positive upper enclosure
  by fixed-point binary powering. Upward rounding after each
  square or multiply keeps the bound sound. The bounded-depth
  recurrence needs at most sixteen binary steps at one index.
  `censusGuard_of_fast_computation` verifies the resulting row
  interface, including its use in the self-mode mass generator.
- `firstBlockAllRates` checks **all 2,116 boxes of the first n
  block** with `decide +kernel`. It evaluates the actual
  bit-length, log, binary exp, accumulator, and target routines.
  No native decision axiom or externally supplied numerical
  witness is used for this batch.

The first block validates the verification route, not the
remaining 209 sample-size blocks. Other parameter regimes of
Conjecture IV.1 also still need further Lean work. The complete
written and externally replayed proof is in [FULL-IV1.md](FULL-IV1.md).

As an external cross-check, `python3 replay-finite-fast.py`
reruns the full integer census with this binary-power enclosure
and always reserves the 2^−64 tail. It closed all 9,725,504 boxes in
210 blocks, with margin at least 12,873/1,000,000. This full external
replay is not a full kernel certificate.
