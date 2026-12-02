# Actual fully crossed one-queue-floor construction

This Lean draft uses the center-queue module. It chooses the pivot sink
by averaging, chooses a predecessor center, and takes the other sinks
from an induced out-star among that sink's predecessors. The source
forest is packed in the center's actual predecessor pool. Its exact
occupied cardinality is shown by the disjoint finite union of its
actual stars. The sink leaf allocator erases all occupied core and
source seats, allocates the other sinks' leaves first, and then gives
the required leaves to the pivot. It permits the pivot sink to be the
only sink. A generalized assembly lemma only asks the roots, not the
whole occupied regions, to be incident to the global center.

The final theorem returns the actual injective WingVertex embedding.
Inputs are the source queue's global indegree floor and the sink
queue's global outdegree exclusion, plus the exact tournament sizes,
total bundle sizes, and numerical sink-slack upper bound. Under
avoidance one can derive the latter outdegree exclusion from the
center-queue lemma; the symmetric one-queue branch and fully crossed
global theorem are not stated by this module.

## Exact replay

From the repository root:

    sha256sum -c research/sumner-diameter-four-one-queue-lean/SOURCE.sha256
    cd lean
    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourOneQueue 2>&1 | tee radius-two-one-queue-verification.log

Require exit zero and all five built-in axiom audits free of `sorryAx`.
The reversed branch and full radius-two theorem are not verified by this file.
