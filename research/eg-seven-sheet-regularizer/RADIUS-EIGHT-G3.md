# Radius eight excluded by the gain-five core-twelve bound

In the seven-sheet weighted-K4 lift with lengths `(1,1,2,2,1,29)`
and gains `(1,1,3)`, every simple cubic matching completion avoiding C4,
C8, C16 and C32 differs from every simple deck-invariant reference by
at least **nine removed matching edges** (symmetric difference at least
eighteen). This is a fixed finite obstruction, not the full conjecture.

The core-twelve exclusion forces at least four touched original orbits
(see CORE-TWELVE-G3-EXTENSION.md). At budget eight, a strict witness requires
at least seven removals in its support. If its support consists of
at most two orbits, then at most one other orbit can be touched:
this bans all strict unary and binary supports outright. In particular
this proof needs no two-phase primitive or higher soft bundles.

Each higher strict support similarly needs seven or more removals.
Each soft unary or binary support needs at least four removals.
If the smallest active strict support has at most five orbits,
the replayer tests count vectors that place seven or eight removals there,
require at least four touched orbits total, and satisfy all current
demands. An outside deletion may lie in an orbit not selected yet;
this is a necessary relaxation, not an assertion about actual edge
placements. Without a small anchor, other valid cases may be retained
to be searched instead. Three disjoint soft supports already need at
least twelve deletions. These checks suffice to exhaust the search.

The certificate has 33,882 higher strict literal families. Native
discovery and independent static Python replay both exhaust 18,423 nodes.
The independent checker verifies each higher support on the actual
lift and uses bitset count vectors; it does not run or trust the
discovery code. Run `bash replay_radius_eight_g3_small.sh` beside
`replay_center_radii.py` from the small gain-five radius-eight package and the same published primitive dependencies as the gain-three radius-seven
wrapper, and `bash replay_core12_g3.sh` for the separate core exclusion.
