# Exact leading-subset median-order reflection

For any finite vertex set and nonnegative integer directed pair weights,
the DP optimum equals the greatest forward score of a permutation.
The leading-set recurrence selects the last vertex. Lean proves an
attainment theorem, an upper bound for every permutation, and that
appending a vertex is optimal precisely when the prefix is optimal
and its last-vertex Bellman transition attains the new optimum.
Using weight 0 or 1 for a tournament gives the usual median score;
none of these abstract DP statements needs the tournament axioms.

`leadingCheck` is a kernel-reducible Boolean for a proposed optimal
order; it also rejects repeated vertices or the wrong vertex set.
`tableCheck` instead verifies a supplied table by checking the
Bellman equation on every subset of a fixed universe. A passing
check forces every relevant entry to equal the true optimum;
no trust in the table generator or subset traversal is required.
The mathematical recurrence permits tabulating one value per
subset. Its executable reference directly expands recursion and
does not itself implement a scalable memoizer.

`ExistingScoreBridge.lean` verifies both interfaces against exactly
the Boolean arc score and global permutation premise used by the
prior median branch/deadline proof. Its sole vendored dependency is
the unchanged `MedianFeedbackLocal.lean` from the earlier Lean bundle.
Five kernel fixtures exercise an optimal order, a nonoptimal order,
a repeated vertex, an exact table and a falsified table.

This does not validate a large atlas, certify the completeness of a
tournament or tree roster, prove a per-tree embedding certificate,
or prove an end-to-end Sumner statement.

## Reproduce

Use Lean 4.27.0 with Mathlib in LEAN_PATH, and run `sh replay.sh`.
Optionally set LEAN to the desired executable. No `native_decide`
or added axioms; the checked fixture proofs use kernel reduction.
