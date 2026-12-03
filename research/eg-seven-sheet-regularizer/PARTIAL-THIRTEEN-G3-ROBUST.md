# Every thirteen-orbit gain-three partial core requires four deletions

In the seven-sheet weighted K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,3)`, any partial matching of thirteen complete
shifted orbits still contains C4, C8, C16 or C32 after any three
or fewer individual matching-edge deletions. The locations of
the deletions are arbitrary and other matchings cannot remove
intact cycles.

There are 1,812 unary and 456,841 binary radius-three primitive
exclusions and 251,155 higher literal families. A separate
expanded-graph audit verifies that each higher witness uses
at most two added edges from any one orbit. Each removed edge
then hits at most two of the seven deck translates; three
removals cannot meet them all. The certified literal lengths are
14,007 at C8; 83,513 at C16; and 153,635 at C32. Static bitset
matching exhaustion using only their supports and the checked
primitive exclusions takes **211,295** nodes. It is independent
of the in-tree cycle discovery (235,944 nodes in its final seeded
pass).

For any target-free cubic completion, this imposes at least four
deletions outside any selected pair of reference orbits. In
particular a reference losing only ten edges could not lose seven
or more among any pair, so strict unary and binary supports
become outright incompatible.

Run `bash replay_g3_partial13_robust.sh` alongside the published
radius-three primitive sources. The replay does not depend on
unverified seeds or process history. This is a fixed finite
result, not a solution of Erdős–Gyárfás or a Lean proof.
