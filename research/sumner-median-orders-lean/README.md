# Four-core median-order geometry in Lean

This staged source starts with an actual finite tournament, its abstract
arc relation, and the finite vertex set. It uses a maximum of the finite
set of list permutations to choose a duplicate-free maximum-forward
order of exactly those vertices. The optimum definition counts every
forward arc, with no local-feedback axiom.

It then proves:
- Restricting to any contiguous interval preserves maximality. The two
  cross-boundary arc sums are invariant under the internal permutation.
- Moving the appropriate endpoint across the interval establishes both
  endpoint feedback inequalities. The tournament axiom partitions their
  incident arcs exactly, so integer rounding is obtained without an
  assumed half-degree premise.
- For the exterior split, counts are the real cardinalities of filtered
  finsets in the actual order. Compatible central seats are subtracted
  exactly once.
- Two wrappers connect these geometric facts directly to the kernel-
  checked #271 alloc_of_capped_window theorem. The wrappers prove real
  unbounded allocations after a window and job-to-anchor correspondence
  are supplied. All duplicate-freeness and endpoint freshness facts are
  extracted from the simple order in these wrappers.

The remaining window-side gap is to build the selected split and window
from the typed finite certificate: choose one (width, offset) uniformly
for the capped state, match a locally maximal induced word, decode its
core / inside-leaf injection, and furnish the seated-job equalities and
capped Fits proof. This file does not certify the table, construct the
heart/inside embedding, or formalize the analytic mixed-star/caterpillar
fallbacks. It makes no complete four-internal-vertices Lean claim.

## Required exact verification

Use the installed math-proofs Lake checkout at
8eecbf29c38feb696d4d867b770f7952fb60acf9 (#271) or a descendant,
with the #271 window allocation dependency. The tournament relation and its pools are defined locally so this branch is independent of the separate Hall-repair PR.

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentFourCoreWindow
    lake env lean /absolute/path/TournamentMedianOrders.lean | tee /tmp/median-orders-lean.log

Require exit zero and eleven clean built-in axiom audits (no sorryAx).
There is no local Lean/Lake executable in this executor; this is a draft
with explicit replay, not a verified kernel pass. No remote edits or
installation were made.
