# Rank-compressed signed-wing allocation

Lean source draft for the core combinatorial argument in the sealed
signed-wing theorem. For one sign, each positive bundle carries its
actual distinct natural offset in [0,h), its actual window credit
at most that offset, and a real compatible exterior Finset. No leaves
are placed in the window. Credits may tie.

The main inequality is proved by counting, not by assuming that
independent sorting preserves an order statistic. In descending credit
order, every offset up to and including a given job of credit c is
at least c. These offsets inject into [c,h), so with s total jobs and
r jobs later this gives c+s ≤ h+r. The r later jobs have total demand
at least r, even when each positive multiplicity is capped at 3.
Thus the normalized constraint holds with e=h−s−1 (e=0 if s=0).
The file constructs Fits both before and after capping. It proves
existence of a descending sort and sends the derived certificate to
the kernel-verified #271 allocator, obtaining a concrete exact-size
disjoint allocation. The mixed and one-sign host-order inequalities
are also checked separately.

Remaining geometric premises: choose a core copy in the middle of an
actual median order, connect its oriented anchor offsets and credits to
these rows, and supply actual exterior cardinality estimates and
disjoint regions. This file does not duplicate the median-order
module, does not rely on #267, and does not import an oriented spine
or three-leaf embedding theorem. Same-parent dual signs are handled
by applying the independent one-wing theorem in disjoint regions;
we do not formalize the final two-sign core-plus-leaves map here.

## Required exact verification

Use an installed math-proofs checkout containing exact verified #271
(8eecbf29c38feb696d4d867b770f7952fb60acf9) or descendant:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentFourCoreWindow
    lake env lean /absolute/path/TournamentSignedWingRank.lean | tee /tmp/signed-wing-rank-lean.log

Require exit zero and six clean axiom audits with no sorryAx.
No local Lean/Lake executable was available for this new source;
this is a replay-ready draft, not a kernel pass or a statement about
historical priority. No remote edits or installations.
