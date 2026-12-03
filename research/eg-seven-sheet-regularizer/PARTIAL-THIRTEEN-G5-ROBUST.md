# Every thirteen-orbit gain-five partial core requires four deletions

In the seven-sheet weighted K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,5)`, any partial matching of thirteen complete
shifted orbits still contains C4, C8, C16 or C32 after any three
or fewer individual matching-edge deletions. No constraint on
the locations of those deletions is assumed.

The radius-three unary and binary primitive families can be replayed
with the existing independent primitive verifiers. For each of
47,534 new higher literal cycles, an independent lifted-graph audit
checks at most two matching edges from any particular orbit. Each
deleted edge thus hits at most two of the seven deck translates, so
three deletions cannot hit them all. The exact native discovery and
independent static matching search exhaust 39,216 and 33,041 nodes
respectively, including discarded quotient positions.

Given any target-free cubic completion and invariant reference (L),
write (c_x) for the number of deleted matching edges in reference
orbit (x), and (r) for the total loss. The thirteen orbits other
than any given distinct pair (x,y) need at least four deletions.
Necessarily (c_x+c_y\le r-4) for every pair. This condition uses
only the old deletions, not where the replacement edges go.

Run `bash replay_g5_partial13_robust.sh` alongside the published
radius-three primitive sources. This is a fixed finite result,
not a solution of the Erdős–Gyárfás conjecture or a Lean proof.
