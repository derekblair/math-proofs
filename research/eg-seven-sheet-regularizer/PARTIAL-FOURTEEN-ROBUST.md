# Fourteen reference orbits cannot be made target-free by three deletions

For each fixed seven-sheet weighted K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,3)` or `(1,1,5)`, choose any compatible matching of
fourteen complete shifted orbits. Delete any three or fewer individual
matching edges from their union. The remaining partial graph already
contains a C4, C8, C16 or C32. The deletions can be placed freely;
in particular this does not assume one deletion per touched orbit.

A consequence for an arbitrary simple cubic target-free completion
is that, relative to any deck-invariant reference completion, if one
reference orbit has been removed in full then the total reference
edge loss is **at least eleven**. Indeed that full loss consumes
seven deletions, so loss of at most ten leaves at most three deletions
among fourteen other orbits, which is impossible. This does **not**
exclude all radius-ten completions unless the case with no fully
removed reference orbit is separately closed.

A family of all seven deck translations of a literal target cycle is
a valid robustness cut whenever no three selected added edges meet
all seven translates. In the new higher-arity witnesses every involved
orbit contributes just one matching edge to the cycle (so its
translates are pairwise disjoint in these edges). The verifier checks
directly against all possible three-deletion covers. Binary primitives
are independently checked on the actual lift. The exact search tries
each shifted orbit incident to an open quotient position, or discards
that position if enough remain to select fourteen.

| Gains | Unary | Binary | Higher retained | Independent matching nodes |
|---|---:|---:|---:|---:|
| (1,1,3) | 1,812 | 456,841 | 24,620 | 20,852 |
| (1,1,5) | 1,812 | 459,723 | 5,749 | 6,132 |

Run `bash replay_partial14_robust.sh` beside the already published
`robust_unary.cpp`, `robust_binary.cpp`, `independent_robust_binary.cpp`,
`symmetry_cuts.hpp`, `noninvariant_pool.py` and `shape_replay.py`.
This is a fixed finite result, not a resolution of Erdős–Gyárfás
and not a Lean formalization.
