# Fully crossed radius-two: actual moderate host embedding

This independent Lean module integrates the moderate branch in the
radius-two proof. It assumes a finite tournament of exact proposed
order, positive source/sink arm counts and their explicit leaf sums,
the moderate slack inequalities, and the condition that no vertex
meets both queue-capacity scores. It does not assume a partition,
chosen center, or already-placed arms. It constructs low and high
score classes, proves disjointness, exhaustiveness, and induced
cardinality bounds, and uses the formal arithmetic lemmas to obtain
a crossing quota. Then it chooses the center, embeds all source/sink
arms, and allocates both signs of leaves in a single disjoint queue.

CrossCore is the center plus individually indexed source/sink arms.
CrossArc defines the two required directions from those arms to/from
the center. The final theorem returns an actual arc-preserving embedding
of WingVertex into the host subtype, including every individual leaf.
fill_crossed_core is reusable: actual core seats and per-arm degree
floors are enough, with no score partition or maximum-forward premise.
allocate_uniform_pools is independent of all tournament geometry.

The exact reduction from avoidance to noCenter, the extreme and
one-queue branches, and the pure/mixed aligned median branches remain
outside this module. No full theorem about arbitrary diameter-four
tree encodings is claimed. There are six built-in axiom audits.

## Exact required verification

From the repository root:

    sha256sum -c research/sumner-diameter-four-moderate-lean/SOURCE.sha256
    cd lean
    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourModerate 2>&1 | tee radius-two-moderate-verification.log

Require exit zero and all six built-in axiom audits free of `sorryAx`.
This does not verify the remaining diameter-four branches or the
theorem for arbitrary trees.
