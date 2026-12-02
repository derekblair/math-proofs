# Actual sharp signed-star base

This isolated module proves the zero-arm case, including the single
arc. It chooses an actual vertex meeting both degree quotas by
counting the two induced bad sets (zero quotas impose no condition).
Then it takes actual distinct leaf sets and returns an injective map
into the host preserving all incoming and outgoing star arcs. It
applies to every finite host with at least 2(I+O) seats and I+O>0.

Run in an installed #271 checkout containing the verified large
extreme module and signed-wing assembly:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge
    lake env lean /absolute/path/TournamentSignedStar.lean | tee /tmp/signed-star-lean.log

Require exit zero and two clean built-in axiom audits without sorryAx.
This draft was not kernel checked locally. No remote edits or installs.
