# Fully crossed constructive peripheral extension

This Lean draft derives the exact PeripheralCase interface of the
fully crossed driver using proper smaller-tree copies only. It splits
the indexed full vertex type into the kept proper tree and the
removed index-zero source plus its individual leaves. It proves a
left inverse for that splitting and counts the exact image of the
proper copy. The extra high score supplies exactly as many unused
out-neighbor seats as the removed bundle needs. The final injection
realizes all demanded arcs, including the pivot-to-center arc,
without altering the proper copy.

To derive both peripheral directions, the module restricts to a
subtournament of precisely twice the proper tree's order minus two,
and invokes the smaller-copy premise only there. The exact existing
arc reversal makes the source argument also handle a high-indegree
sink pivot. One-sided proper trees are allowed in these premises;
no separate induction or one-sided base theorem is claimed here.

Exact replay after integrating TournamentDiameterFourDriver:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourDriver
    lake env lean /absolute/path/TournamentDiameterFourPeripheral.lean | tee /tmp/radius-two-peripheral-lean.log

Require exit zero and five clean axiom audit lines with no sorryAx.
This draft is not kernel-verified; no local toolchain, installs,
or remote changes.
