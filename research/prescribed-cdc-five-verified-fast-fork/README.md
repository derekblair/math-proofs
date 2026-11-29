# Verified faster word-row fork for five marked circuits

Ordinary Lean proves that the new executable word-row fork implements
the reference XOR-and-tau membership semantics, conditional on the
two existing literal low-table audits. This proof covers choosing the
smaller active row, memoized sparse keys, early exit when a row is
full, and the dense-row pigeonhole cutoff. The fast_fork_eq theorem
uses only ordinary axioms. The existing literal audit instances use
native_decide with disclosed compiler trust.

FastProofShard substitutes that fork in the previously tested
closure loop. It does not claim a universal equivalence to the old
imperative fork, nor verify the residual size gate, packed permutation
tables, dictionary search, or catalogue induction. The recorded
[0,1024) comparisons passed for both engines on the identical
51,807-row catalogue: about 307 s vs 397 s wall time in one sequential
run. This is a finite-shard comparison, not a general asymptotic
performance claim or an end-to-end Lean proof.

Replay: put Lean 4.27 and its leanc on PATH, point LEAN_PATH at the
pinned Mathlib and package build paths, and run:

    bash replay.sh /path/to/verified/profiles.txt 0 32

Omit the two indices for the short default; MODE=prior compares the
prior imperative fork through the same build. The earlier literal
closure README explains how to reconstruct the exact input catalogue.
