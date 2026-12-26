# Capacity shortcut, checked in Lean

For the chart-23 capacity shortcut, the list xs contains one Boolean
per selected inside point, true if it lies in the tested half.
Thus its length models k minus quota, and countOff is the number of
selected inside points in that half.

Min11Capacity.fast_capacity proves the three-outcome budget check
(reject, accept without counting, or count with early rejection)
equivalent to the old inequality, for every finite Boolean list and
all integer half counts, thresholds and quotas. This is the abstract
arithmetic and loop lemma; it does not certify the C++ implementation,
the partition data, other pruning predicates, or the global exclusion.

Reproduce: lean +leanprover/lean4:v4.34.1 --trust=0
-DwarningAsError=true --stdin < Min11Capacity.lean
