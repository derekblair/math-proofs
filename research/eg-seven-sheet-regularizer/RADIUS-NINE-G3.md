# Radius nine excluded for the gain-(1,1,3) 238-vertex starter

For the fixed lift with lengths `(1,1,2,2,1,29)` and gains `(1,1,3)`,
every simple cubic matching completion avoiding C4, C8, C16 and C32
differs from any simple deck-invariant reference by at least **ten removed
matching edges** (symmetric difference at least twenty). This is not a
proof of the full conjecture and is not a Lean formalization.

The core-twelve theorem forces at least four touched reference orbits.
A strict unary family needs seven deletions in one orbit and leaves at
most two elsewhere, so it is excluded outright. For a strict binary
support, at least two touched orbits must be outside the support;
therefore exactly seven deletions lie inside. If two literal families
on that pair have different relative deck phases, the seven removals
must partition the deck shifts for both phases. Prime-order deck
translation forces all seven to be in one orbit, leaving at most
three touched orbits total and giving a contradiction. Thus the
464,278 gain-three two-phase exclusions remain valid at radius nine.

The remaining strict supports each need seven deletions; soft supports
each need four. At budget nine, at most two deletions lie outside a
selected strict support. The exact count-vector test for a smallest
strict support of size at most five places zero, one or two deletions
outside it, allows repeated outside labels and future labels, and
requires four positive total counts. It imposes all active lower
demands. This necessary relaxation can reject a partial reference
independently of replacement-edge geometry. Without a small anchor,
the solver may retain extra possibilities.

There are 174,963 higher strict literal families; a separate literal
audit verifies each has exactly one edge from each support orbit,
so seven distinct translated copies require seven deletions.
Native discovery and static clause replay both exhaust 185,929 nodes.
The published staged wrapper also includes an independent Python
bitset-count replayer; the certificate does not depend on the original
anchored search. Run `bash replay_radius_nine_g3.sh` beside the gain-five
radius-seven primitive sources and `replay_center_radii.py` from the
small gain-five radius-eight package. Run `bash replay_core12_g3.sh`
for the separately established core premise.
