# Charted cubic graph to prescribed five-cover

`charted_cubic_to_prescribed_five` composes the original cubic
graph cut premise, arbitrary finite-tree normalization, the
abstract marked solver, and the actual prescribed five-cover.
The prescribed circuits are supplied as finite cyclic charts,
with their vertices bijectively indexing the leaves of each mark
and exactly two prescribed incidences (preceding and following)
at each vertex. The proof routes a zero-sum load by cyclic prefix
sums, extends the flow while preserving every tree edge, and
applies the previously checked cover replacement on the
original graph edge subtype.

All graph implications use ordinary Lean. This theorem is still
conditional on the abstract robust solver and on the explicit
cyclic chart data. A general construction of those charts from
unindexed circuit witnesses, and the composition of the packed
five-mark checker into the abstract solver, are not proved here.
Use `./replay.sh` in the pinned Lean 4.27.0 Mathlib environment.
