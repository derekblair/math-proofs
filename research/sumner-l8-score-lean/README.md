# Final n18 L8 row: score reduction and numbered witness

Depends on the corrected, kernel-verified #267 head
b0603ced918537fdca00a8eb2034a3482e1131f4 (in particular on
Mathproofs.Combinatorics.TournamentL8Embedding).

This extension encodes the exact 17 arcs on the original Fin 18
labels, with no renumbering hidden in the theorem. It converts the
near-regular grouped witness into an explicit injective numbered
map. It independently checks the four score windows from the
literal job-order/capacity pairs, and proves that their complement
has both indegree and outdegree at least 15. The generic same-side
two-job lemma removes the exact order of the first placement, not
its capacity. The last theorem combines the numbered near-regular
embedding with the four score windows.

The four imbalanced *embedding* certificates remain an explicit
premise of the last theorem. This file does not prove rootless branch
capacities at orders 6, 11, or 12 or connect their archived external
proofs to Lean. The queue lemma here is a disjoint-seat-selection
lemma, not a formalization of the branch embeddings. Thus this
is not an unconditional Lean proof of the last row or of order 18.

## Exact required verification

From the existing installed math-proofs Lake root at the pinned
#267 head or a descendant:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentL8Embedding
    lake env lean /absolute/path/TournamentL8Score.lean | tee /tmp/l8-score-audit.log

Require exit zero and seven clean built-in axiom audits (no sorryAx).
No Lean executable was available to check this new source here.
Source should not be described as kernel-verified before exact CI.
No remote writes or installations were made.
