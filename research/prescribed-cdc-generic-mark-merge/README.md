# Exact rooted graph/tree mark-collapse semantics

For any surjective relabelling, ordinary Lean proves that the
merged tree describes exactly the pulled-back cut assignments and
inherits all nontrivial robust cut constraints. Colorings push and
lift along the quotient, with the actual summed load on every
merged label. At a map collapsing exactly two labels, equal
merged loads differ by a single common translation at the two
collapsed labels in characteristic two.

A branch closed under those two-label translations is saturated in
the quotient fibres. It then restores an actual solution from a
merged zero flow or even from a merged prescribed demand, in both
orientations. This is a semantic local bridge, conditional on the
smaller robust theorem where that is invoked. It does not identify
the five-mark checker's raw packed period predicate; a separate
word proof can use the two-label kernel here. Sparse terminal
catalogue coverage is also separate.

Run bash replay.sh with Lean 4.27.0 and the pinned Mathlib build
directories on LEAN_PATH.
