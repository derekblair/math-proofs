# Fully crossed orientation reversal

Standalone Lean draft atop the verified #271 moderate module. It
defines the opposite tournament on exactly the same vertices, an
involution on explicitly indexed heart/leaf vertices that swaps sources
and sinks, and a proof it reverses every required arc. The final lemma
transports an actual embedding with swapped arms in the reversed
host into the original host. This is combinatorial graph transport,
not a numeric duality assertion.

Exact replay in the installed #271 checkout:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourModerate
    lake env lean /absolute/path/TournamentDiameterFourReversal.lean | tee /tmp/radius-two-reversal-lean.log

Require exit zero and four clean axiom audits without sorryAx.
The module has not been kernel-checked here. No remote changes
or installs were made.
