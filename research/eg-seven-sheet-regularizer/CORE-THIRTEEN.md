# At most twelve full matching orbits for both 238-vertex starters

Fix the immutable seven-sheet weighted-K4 lift with lengths
`(1,1,2,2,1,29)` and the non-tree gains either `(1,1,3)` or
`(1,1,5)`. Let an arbitrary simple cubic completion use an added perfect
matching on the 210 degree-two vertices. A **full orbit** is a set of seven
translated matching edges all present in that completion.

Neither starter can have a target-free completion containing thirteen
full orbits, where the targets are C4, C8, C16 and C32. A larger full-orbit
core contains a thirteen-orbit subcore. Consequently at least
**21 of the 105 additions lie outside full orbits**. Relative to any simple
deck-invariant reference completion, at least three distinct reference
orbits must each lose some edge; otherwise thirteen unaltered reference
orbits would be full in the target. The core theorem is separate from any
bound on the total number of removed reference edges.

For completeness, a full orbit cannot lie in a single position fiber:
a nonzero shift gives degree two there and a zero shift is a loop. The
other full orbits are therefore position-disjoint, with each shifted
orbit joining two of the thirty degree-two positions. It suffices to
exclude any partial matching of thirteen such orbit pairs already in
the immutable lift plus the selected full orbits. A literal target cycle
in that graph survives any extension of the matching.

## Source replay

Run `bash replay_core13.sh` beside the already published
`unary.cc`, `binary.cc`, `binary_verify.cc`, `shape_replay.py`,
`noninvariant_pool.py` and `replay_noninvariant.py`. Pass `3` or `5`
to run one case only. The wrapper uses a temporary directory and needs
no network, precomputed files, or seeded higher clauses.

The new native discovery tool branches on the next open quotient
position, selecting a compatible orbit or discarding the position.
Whenever it adds an orbit, it checks for a simple literal target cycle
through the sheet-zero representative edge of that orbit. This is
sufficient for discovery because every cycle newly created by the addition
uses an edge in that orbit and translates to one through the representative.
The alternate path is split into lengths `k/2-1` and `k/2`; the two paths
must meet only at their common endpoint, and avoid the opposite root.
Each rejection emits its literal cycle and exact supporting orbits.

The native program is only a certificate generator. A separate previously
published expanded-graph checker verifies every binary primitive. The
independent Python replayer validates the actual unary and higher cycles
and exhausts the complete quotient-position search using just their
supports. In particular, it does **not** need to trust the native branch
order, the half-path scan, or the discovery cut counts to rule out a
core. This is a fixed finite obstruction, not a proof of the full
Erdős–Gyárfás conjecture and not a Lean formalization.

| Gains | Checked unary | Checked binary | Distinct generated higher | Native discovery nodes | Independent replay nodes |
|---|---:|---:|---:|---:|---:|
| (1,1,3) | 1,840 | 445,954 | 207,341 | 198,424 | 139,830 |
| (1,1,5) | 1,842 | 448,027 | 34,714 | 28,246 | 25,240 |
