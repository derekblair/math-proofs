# Exact finite enumeration of canonical rooted signed trees

For each requested vertex order, the generator allocates the remaining
link budget between the first signed child and the sibling suffix.
It tries both signs and checks that the literal child ordering is
nondecreasing under the exact previously verified key. It uses a
finite set with structural equality, not a hash table or an assumed
external census. A separate fuel parameter makes termination explicit.

Lean proves that membership is exactly the specified order and a
fixed point of recursive normalization. The packed key roster
preserves cardinality. Every actual finite rooted oriented tree
has precisely one literal representative, by the actual-grammar
coverage and the exact two-way rooted canonicality proofs.

For the reverse semantic bridge, `SyntaxTree.lean` proves every
signed grammar word actually defines an oriented Mathlib tree. The
undirected graph is connected, and its edge set has one edge per
grammar child link: each graft partitions its unordered edges into
its left child, its right suffix, and the single root attachment.
Then `ProjectedUnrootedRoster.lean` takes the finite image under the
canonical unrooted/reversal key, proving soundness, coverage for every
actual oriented tree of the exact order, and that equality is exactly
unrooted directed isomorphism or global reversal. This image uses a
noncomputable semantic key and is not an executable large census.

Kernel-only `decide` controls verify counts for n = 0,1,2,3,4,5
as 0,1,2,7,26,107. This simple reference recurrence does not
materialize a scalable memo table, enumerate order 14 in the
kernel, or certify numerical counts of the optimized JavaScript
unrooted census. It does not prove per-key tournament embeddings.

The input modules are restored from prior pinned Lean sources.
Use Lean 4.27.0 and matching Mathlib on LEAN_PATH.
Run `sh replay.sh`; LEAN can select a different executable path.
