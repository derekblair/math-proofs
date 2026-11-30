# Lean soundness for the 32-grid and verified cached arithmetic

`middle_sparse_of_coarse_secants` verifies the analytic bridge
for the 317,265-row route described in [SECANT-CENSUS-LEAN.md](SECANT-CENSUS-LEAN.md).
This is the **coarse** (j/32)^2 intensity grid, not the older /64
grid. The proofs use the scale-1024 caps, include the clipped
final interval, and bound its exact integer log and exp calculations.
`coarseGuard_of_all_blocks` reduces the entire sparse-middle
case to its precise 210 finite block conditions.

Two kernel batches now pass with `decide +kernel`:

- `firstTwelveCoarseBlocks`: 2,001 directed comparisons
  across the first twelve sample-size blocks on the /32 mesh.
- `firstEightSecantBlocks`: 2,223 comparisons across
  the first eight blocks on the independent /64 mesh.

The proofs do not use native_decide. These initial batches are
not the full corpus of comparisons.

## Shared arithmetic for the remaining blocks

The factorial cache performs a prefix sum in one pass, instead
of separately accumulating a factorial for each observed count.
A block shares a mass array, each intensity box shares a deviance
array across all three tilt rates, and the executable checker
shares the exponential table across all blocks. Lean proves
`cachedRow_eq`: each cached row is exactly the uncached,
analytically verified row. `coarseGuard_of_cached_check` is
the exact soundness bridge if the executable predicate
`checkCachedCensus` is proven equal to true.

This file does not prove that predicate or verify the remaining
198 blocks in the kernel. The external all-integer /32 replay
continues to pass all 317,265 comparisons. The remaining
analytic regimes also still need Lean work.

## Replay

From this directory with the pinned Mathlib environment active:

    bash VerifyCoarseCensus.sh coarse-batch lean -j1 --stdin
    bash VerifyCoarseCensus.sh cached lean -j1 --stdin
    bash VerifyCoarseCensus.sh fine-batch lean -j1 --stdin

Exact stitched SHA256 values, in that order:

    ffc7b13b2da65b72a6bb86a4171a7d19329da61d276c3bc3f7bc03a4784a17e4
    bba8aafcd51467ea60c1e1a4863a154c79455a2aa18796efa23c814296426a06
    1ddb55874572ceec59a8bf2531a4128d0cc789fd6764bb9409de87cc7acd1515

All three clean Lean 4.34.1 replays used Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
and only the standard axioms propext, Classical.choice, and Quot.sound.
