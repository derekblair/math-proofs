# Exact canonical keys for rooted directed trees

The signed grammar first sorts each signed child by (child order,
exact natural packing of its signed child word). This comparator
is injective, so sorted child lists are equal exactly when the
original literal lists are permutations. Recursive normalization
sorts at every vertex; it is idempotent and preserves the
semantic rooted directed isomorphism type.

The reverse implication is also checked: an arbitrary supplied
rooted directed isomorphism sends child roots to child roots
and preserves their attachment signs. Undirected internal reach
to the child root then forces the entire child fiber into that
fiber. Lean constructs the resulting bijection of child slots
and a rooted directed isomorphism of every paired child.
Induction on the smaller child size gives equality of normalized
child lists up to permutation, and hence equality of normalized
packed keys.

The top-level equivalence is
`normalized_key_iff_rooted_directed_iso`.
This is about literal signed grammar semantics (normalization of
actual rooted tree presentations follows by their separate
grammar realization theorem). It does not assert unrooted
center equivalence, global-reversal identification, completeness
of the optimized order-14 roster, or a tournament embedding
theorem.

Use Lean 4.27.0 with matching Mathlib on LEAN_PATH.
Run `sh replay.sh` (optional LEAN overrides executable).
