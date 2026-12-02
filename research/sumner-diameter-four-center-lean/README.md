# Fully crossed single-center star queues

This Lean draft converts the dependent Packed output of two queue runs
into individually named roots and leaves with pairwise disjoint used
sets. For a host vertex meeting both queue capacities, it runs the
source queue in that vertex's actual in-neighborhood and the sink
queue in its actual out-neighborhood. Irreflexivity and asymmetry make
these seat sets disjoint and exclude the central vertex. The output is
one injective map from the explicit CrossCore/CrossArc WingVertex
skeleton, with every individual leaf and arc, into the actual host.

The avoidance corollary discharges the noCenter condition of the
moderate partition theorem once the numerical capacities are identified
with the two ordered queue capacities. No moderate, extreme, one-queue
floor, or arbitrary radius-two encoding theorem is claimed here.

## Exact replay

From the repository root:

    sha256sum -c research/sumner-diameter-four-center-lean/SOURCE.sha256
    cd lean
    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourCenter 2>&1 | tee radius-two-center-verification.log

Require exit zero and four clean built-in axiom audits with no
`sorryAx`. This does not verify the other diameter-four cases.
