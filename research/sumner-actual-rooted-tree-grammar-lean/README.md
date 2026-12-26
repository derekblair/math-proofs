# Actual rooted tree to signed grammar

`ForestAssembly.lean` proves that recursively grafting any finite
indexed family of signed rooted grammar branches preserves the
precisely specified disjoint internal relations and signed root
attachments. Its explicit vertex equivalence maps the global root
to the grammar root. `ActualRootEncoding.lean` recodes actual
Mathlib tree components, preserving all directions and excluding
cross-component edges. Induction on the finite original vertex
count gives a realization for every finite rooted oriented tree
in the signed grammar, preserving the chosen root and every arc
in both directions.

The semantic vertex count equals the grammar order. The returned
raw literal natural key decodes at the actual order and lies in
the finite bit space of width 3n−1. Thus every oriented tree of
order 14 has a rooted realization among the 41-bit raw keys. That
statement concerns the complete raw key space, not membership in
the optimized numerical census. No child-sort canonicality,
undirected-center normalization, optimized roster completeness,
or exact per-key tournament certificates are asserted.

The three files under inputs/ are unchanged pinned project
artifacts for the grammar, the component cut, and tree attachment.
Use Lean 4.27.0 with matching Mathlib on LEAN_PATH.
Run `sh replay.sh`; LEAN can select the executable.
