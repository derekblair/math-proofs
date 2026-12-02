# Diameter-five one-sign two-center core

This self-contained layer (on the verified extreme-large degree facts,
reversal, and signed-wing assembly) formalizes the exact one-sign core
used by the enlarged four-queue theorem. For a prescribed center arc
c→d and a+b=K leaves of one sign, it returns an actual injective map
into a tournament with 2K seats when both a,b are positive. It also
covers all splits in 2K+2 seats for K≥1.

The proof splits on one versus multiple high-indegree vertices. A
unique high vertex forces equality in the exact doubled score sum:
it is a universal sink and all other scores are r−1. Both cases
construct the actual pair's compatible finite pools and the required
union bound, then use a two-pool Hall construction. Its signed
transport exchanges the two centers while reversing arcs, and the
final grouped witness is converted to explicit WingVertex embeddings.

The larger four-queue diameter-five theorem is not formalized by this
module. Exact replay in the installed #271 checkout:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge Mathproofs.Combinatorics.TournamentDiameterFourReversal
    lake env lean /absolute/path/TournamentDiameterFiveOneSignCore.lean | tee /tmp/five-onesign-core-lean.log

Require exit zero and seven clean built-in axiom audits without sorryAx.
Not locally kernel-checked; no remote changes or toolchain installations.
