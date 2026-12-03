# None of the gain-three 12-orbit partial cores extends to a cubic completion

Fix the seven-sheet weighted-K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,3)`. The target is simultaneous avoidance of C4, C8,
C16 and C32. There are exactly 384 target-free partial matchings of
twelve full matching orbits, counting distinct shifted quotient
matchings without dividing by further automorphisms. But no target-free
simple cubic completion contains one of them. Thus every such cubic
completion has at most **eleven full orbits** and at least **28 added
matching edges outside full orbits**. At least four distinct orbits of
every deck-invariant reference must lose some edge.

Here the unit being counted is an orbit of seven translated matching
edges, not one edge. A compatible partial core leaves exactly forty-two
deficient vertices. For each of the 384 cores, the ledger names a
deficient vertex whose every possible first partner is forbidden:
the corresponding new edge closes a literal target cycle with a
simple path already installed in that partial graph. Other added
matching edges cannot remove that cycle. This is consistent with the
explicit positive twelve-orbit partial core in CORE-TWELVE-G3-EXAMPLE.md.

The exact matching tree selects a compatible shifted orbit at an open
quotient vertex, or discards that vertex if enough positions remain.
Every new target cycle introduced by adding a shifted orbit contains
some edge of that orbit; it can be deck-translated to use the specified
representative. A cycle through that representative is detected via
two internally disjoint paths from its endpoints to a common meeting
vertex. Exact exhaustion reached 2,202,452 nodes and 384 valid partial
core leaves, each impossible by the independent literal path check.

Run `bash replay_core12_g3.sh` beside the published core-thirteen
primitive sources. It independently checks every leaf's impossibility
and replays all matching branches with an expanded-graph path scanner
that reverses root and half-path order relative to discovery. Every
actually reached partial core must be listed exactly once in the
verified ledger. The replay does not attempt to construct new leaf
obstructions. This is not a proof of the full Erdős–Gyárfás conjecture
and is not verified in Lean.
