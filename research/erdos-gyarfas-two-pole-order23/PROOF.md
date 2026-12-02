# Generic dyadic-free two-poles have order at least 24

The [minimum-edge normalized search](../erdos-gyarfas-unmatched-115/PROOF.md) excludes every dyadic-free two-pole through order 22. Apply exactly its four root shapes, row-stabilizer normalization, and local C4/C8 and surplus-edge pruning at order 23. Every surviving normalized degree-feasible leaf is then tested by exact simple C16 search. At order 23 there are 16,101 tested leaves: every one has a C16. This count is for the normalized tree, not the number of graph isomorphism classes.

The underlying monotone reduction is the same: within any hypothetical two-pole keep an edge-minimal spanning degree-feasible subgraph; an edge with two endpoints of degree at least four cannot survive this minimization. All forbidden-cycle and surplus-edge tests are monotone, all root shapes are exhaustive, and relabeling remaining vertices with identical preceding neighborhoods can make each chosen row a prefix in its equality class. The replay does not use the outer topology and tests a possibly disconnected larger class.

Consequently the connected two-low-joint multiblock branch has order at least 107, or 109 for two or more tiles joined by bridges only. The three-ended case has order at least 153. Any disconnected four-low-joint exterior requires order at least 109. In the unmatched branch with at least one component of order at least 29 the bound is now 119; the ≤28 window still gives 115. These are bounds on the stated structural branches, not a solution to Erdős–Gyárfás or a Lean proof.

Run `bash replay.sh`. Exact order 23 was executed with the same source and command range 21 through 23, taking roughly 56 minutes on one core. Starting directly at 23 skips only previously pinned orders.
