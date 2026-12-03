# Radius ten for the gain-three 238-vertex starter

For the seven-sheet weighted K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,3)`, any simple cubic matching completion avoiding
C4, C8, C16 and C32 differs from every deck-invariant reference by
at least eleven removed matching edges (symmetric difference at
least twenty-two). This is a fixed finite result, not a resolution
of Erdős–Gyárfás or a Lean proof.

The robust thirteen-orbit theorem in PARTIAL-THIRTEEN-G3-ROBUST.md
implies that any two old orbits carry at most six of the removed edges
at budget ten. All strict unary and binary support families need at
least seven removals and are therefore excluded outright. Remaining
strict supports need seven deletions; soft supports need four.
A minimum small strict support is tested by exact count vectors on
its labels, assigning at most three deletions to outside labels.
The test keeps at least four touched orbits by the core-twelve theorem,
and enforces the pair cap of six. In particular, at most one selected
soft unary can occur, as two would require four or more in each orbit.
An outside label may represent a future orbit, which is a relaxation
of the real matching; the exclusion does not depend on actual
replacement-edge geometry.

The native discovery exhausts 29,172 nodes and emits 48,036
higher strict literal certificates. The independent Python checker
verifies those on the actual lift and then replays the reference
matching tree and integer constraints using count bitsets. No phase
primitive is needed. Run `bash replay_radius10_g3.sh` beside the
published radius-six primitives; separately run
`bash replay_g3_partial13_robust.sh` as its complementary-core premise.
