# Radius eleven for the gain-three 238-vertex starter

For the seven-sheet weighted K4 lift with lengths (1,1,2,2,1,29) and
gains (1,1,3), a simple cubic matching completion avoiding C4, C8, C16
and C32 must differ from every deck-invariant reference by at least
twelve removed matching edges (at least twenty-four in symmetric
difference). Together with the gain-five replay this fixes the same
radius for both of these particular starters. This is a finite
computer-assisted result, not Lean and not the general conjecture.

The previous radius-ten result lets the new scan consider exactly
eleven removals. The robust-thirteen constraint excludes an orbit
with at least seven deletions or fewer than four touched orbits, and
enforces the pair cap used by the gain-five finite replay. The phase
and scalar rationale is the same as in
[the gain-five proof](../radius-eleven-g5/RADIUS-ELEVEN-G5.md).
For gain three all the unary, binary and phase data are regenerated
from their gain-three witnesses; gain-five clauses are not reused.
The combined higher arities use both published three-orbit packets:
19,262 base and 16,461 additional checked phase-cap clauses. The
higher strict support list (390,157 distinct supports) is regenerated
from actual lifted cycles in the earlier radius-nine and radius-ten
archives and the new archive here. Every retained strict support
forces at least seven losses. This archive is proof data, not a list
of candidate completions.

Run `bash replay_radius11_g3.sh` in this directory. It validates the
literal cycles and signs of the constraints independently, and then
runs the fixed-clause finite scanner without any discovery or adaptive
constraint generation. The robustness prerequisite has its separate
published replay. This does not verify radius twelve, other starter
skeletons, or arbitrary cubic graphs.
