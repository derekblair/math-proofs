# Rank 4: exact exceptional-row Bellman stage

Run the independent integer replay with `bash REPLAY.sh`. Run both
the independent replay and the kernel check with `bash REPLAY.sh --lean`
using Lean 4.34.1. The Lean source was checked with `lean --stdin` in
61.90 seconds, with 1,611,568 KiB peak RSS. The formal endpoint is
`exceptional_stage_complete`; it depends only on `propext` and
`Quot.sound`. The eight direct `decide` shards for the nonsaturating
states use no axioms.

This is the innermost stage of the adaptive envelope for the last nine
normalized profiles in Tokushige's dimension-34 case. At rank 4 the
three hue counts must each be in [8,15]. After the two 12-coordinate
rows, there are exactly 325 possible count triples of total 24.
Against the supplied 238 laws of the last, 10-coordinate row, Lean checks
the exact failure maximum for every state. On 264 states the first law
gives the maximum possible 1,728; the remaining 61 are checked directly
against all laws. The accompanying TSV reports the whole exact table.

The independent replay regenerates the integer bank with the C++ exporter
from the existing phase construction; it checks equality with the ordered
bank packed into the Lean source, then recomputes the entire table in
Python. This cross-check does **not** turn bank generation into a Lean
theorem. The two earlier Bellman stages, other ranks, and the earlier
118,030,176-profile atlas are not certified by this checkpoint.
