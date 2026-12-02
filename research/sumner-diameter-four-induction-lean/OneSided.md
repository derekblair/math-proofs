# Sharp actual one-sided fully crossed base

Formalization draft of the one-sign core / crossed-leaf base of the
radius-two theorem. It makes no assumptions about the order of the
positive leaf-bundle sizes. It chooses a maximum-forward order with
a middle of exactly 2b seats, places the center first in that middle,
and constructs b distinct actual successors. The rank-i successor is
selected at middle offset at most 2i+1. These deadline representatives
come from actual prefixes and actual endpoint feedback, not a numeric
score hypothesis.

For all incoming sink leaves, the actual compatible left-wing pool
at rank i has at most rank i deficit relative to the total demand.
The generic finite allocator removes the largest rank first and counts
the exact seats it used before continuing. The selected roots and
every individual leaf are then assembled into a real injective
arc-preserving map into the host. The opposite sign uses the verified
arc reversal theorem.

The two base APIs take exact hostOrder, a positive number of occupied
arms, and positive leaf counts. The other arm type is Fin 0 and its
vacuously defined demand function is accepted. This module is not an
arbitrary-sign pure-center theorem, a separate induction, or any
claim about the general Sumner conjecture.

Exact replay in the installed #271 checkout after integrating Driver:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourDriver
    lake env lean /absolute/path/TournamentDiameterFourOneSided.lean | tee /tmp/radius-two-one-sided-lean.log

Require exit zero and five built-in axiom audits with no sorryAx.
No local Lean/Lake binary was available. No remote edits or installs.
