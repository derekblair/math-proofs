# Fully crossed extreme: large indegree floor

Actual host embedding draft for the large-floor extreme case of
the analytic radius-two proof. It chooses the largest source image
s by averaging, takes S=N⁺(s), and identifies actual bad predecessor
and successor subsets of S. On the predecessor side outsiders of
H minus s already meet the crossing quota; the remaining bad subset
is bounded by induced degree averaging. The successor bad subset
has the dual bound. Their union is strictly smaller than S, so an
actual center, actual distinct source roots and actual distinct
sink roots are selected.

The completion first assigns all incoming sink leaves from actual
unused predecessor sets, then all nonpivot outgoing source leaves,
and finally the pivot's largest bundle. The exact used-set subtraction
and common finite allocations prove all seats distinct. The result is
one WingVertex ↪ ↥host preserving every required WingArc, not a
numeric feasibility statement.

The top theorem assumes the previously-derived score partition
coverage with degree caps/floors, the extreme mass threshold,
and the large global indegree floor inequality. It does not prove
the small-floor branch, transport to the reverse orientation, or
a diameter-four theorem for arbitrary tree encodings.

## Exact verification

Use an installed #271 checkout containing the corrected
TournamentDiameterFourOneQueue module and its dependencies:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourOneQueue
    lake env lean /absolute/path/TournamentDiameterFourExtremeLarge.lean | tee /tmp/radius-two-extreme-large-lean.log

Require exit zero and five clean built-in axiom audits, no sorryAx.
No local Lean/Lake was available. This source has not passed CI.
No remote edits or toolchain installations.
