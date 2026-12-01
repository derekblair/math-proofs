# Symbolic mixed-star tournament embedding in Lean

`HubEmbedding.mixed_star_two_n_sub_three` has a type-level finite
host cardinality condition and proves an actual injective
arc-preserving map. The source has one hub, d inward leaves and r
outward leaves, with d,r positive. The arc type admits exactly the
mixed-star arcs. The proof derives the doubled score sum from the
tournament axioms and obtains the correct two-sided host score before
constructing embeddings of the two leaf families. It does not assume
the score identity, enumerate any tournaments, or use the Sumner conjecture.

Verified via stdin and again by compiling the exact source as a fresh
MixedStar.olean and importing that object on a fresh invocation in
an independent Linux build environment, with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The axiom audit reports only propext, Classical.choice and Quot.sound.
No claim about satellites, arbitrary trees, or theorem priority.

To replay with an already built Lean 4.34.1 Mathlib, set LEAN_PATH to
include the compiled Mathlib and dependency directories and run
`sh replay.sh`. From an existing Lake project with those dependencies,
`lake env sh /absolute/path/to/replay.sh` also supplies the search path.
No dependency installation is part of replay.
