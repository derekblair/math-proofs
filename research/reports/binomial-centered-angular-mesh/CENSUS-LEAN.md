# Formal coverage and arithmetic interface for the sparse middle census

Replay in the pinned Mathlib environment:

    bash VerifyCensus.sh lean -j1 --stdin

The stitched input checked on Lean 4.34.1 and Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612 has SHA256
`0d393f928df6f1e9b6475c857994dbd246596343d7045a4302ced8d1f9fdcfd5`.
All listed results use only standard Lean axioms.

- `block_cover`, `intensity_grid_cover` and `rate_grid_cover`
  prove that the sample-size blocks and the clipped squared-intensity
  and rate grids cover every eligible continuous parameter. The
  ceiling choice includes a point lying exactly on the final cap.
- `middle_sparse_of_census` reduces all real sparse parameters
  for p≤1/2 to the exact finite predicate `CensusGuard`.
- `modeLogUpper_sound` and `modeMassUpper_sound` prove the
  directed self-mode factorial, logarithm and exponential arithmetic.
  `devLowerAt_sound` proves the signed log-deviance bound and its
  nonnegative clamp, at a positive, interior intensity.
- `devExpIndex_sound` proves the directed conversion through the
  bit shifts and saturation. `targetNumerator_sound` proves the
  integer square-root floor yields a lower bound on the real target.
- `censusEnvelope_le_rate_of_int` combines directed term inputs
  with one exact integer accumulator comparison. It always adds
  the harmless 2^−64 tail reserve, even in a block whose tail is
  empty. The C++ replay omits that reserve only in such blocks;
  its strictly positive reported margins exceed this difference.

The indexing adapter that builds all directed arrays from the
normalized rational endpoints, and kernel execution or proof
certification of the finite integer comparisons, are not yet
included. This module does not supply `CensusGuard` or prove
Conjecture IV.1 end to end.
