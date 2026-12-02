# Actual fully crossed radius-two dispatcher

This Lean draft integrates the verified #271 center, moderate,
one-queue, extreme-large, and reversal modules. The driver constructs
the actual low/high sets from the absence of a compatible center, not
from a supplied partition. It derives the exact queue slacks and upper
and lower class sizes. The extreme step finds an attained maximizing
prefix, proves the index is not first, and obtains both strong mass
inequalities. Both directions dispatch through the actual reversal of
all arcs in the indexed tree. The final result is an arc-preserving
injective map into the designated host.

Two precise continuation interfaces remain:
- PeripheralCase: the pivot above the two exact peripheral score
  thresholds admits extension of a proper-smaller-tree embedding.
  This driver derives both global score floors from its contrapositive.
- ExtremeSmallCase: the actual geometric small-floor construction,
  with the same argument order as the separately drafted module.
  Both mass inequalities and actual class data are already supplied.

Positive bundle functions are indexed in nonincreasing order, so the
largest bundle is index zero. The ordering assumption fixes labeling
only; no generic reindexing lemma is claimed here.

Exact replay in the installed #271 checkout at f247c56/46351f3 or newer:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge Mathproofs.Combinatorics.TournamentDiameterFourReversal
    lake env lean /absolute/path/TournamentDiameterFourDriver.lean | tee /tmp/radius-two-driver-lean.log

Require exit zero and six clean built-in axiom audit results.
This source is not yet kernel checked; no remote edits or installations.
