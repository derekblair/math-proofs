# Star-forest queues, #271 dependency base

This is an isolated port of the sealed star-forest queue module to the
current #271 module layout. It imports TournamentMedianOrders only,
using the actual Sumner.MedianOrders Tournament, inPool and outPool.
It does not import or copy TournamentHallRepair.

The only ported tournament component is induced degree averaging:
the indegree/outdegree partition, double-sum transpose, doubled
degree identity, and the resulting low-indegree order bound. These
proofs use the same counting argument as the verified #267 lemma,
re-expressed under the #271 definitions. The two exact score identities
are exposed for reuse in the high/low score split.

For positive bundle sizes y_j the module computes exact prefix-based
capacity P. It proves a ≤ P−Y ≤ Y and P−Y ≤ y1+a−1 for descending
bundles, where a is the queue length and Y is the total leaf count.
The actual packing theorem chooses an in- or out-star using 2y seats,
then deletes exactly the used y+1 seats before packing the remainder.

## Required exact verification

From the repository root:

    sha256sum -c research/sumner-star-forest-queue-lean/SOURCE.sha256
    cd lean
    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentStarForestQueue 2>&1 | tee star-forest-verification.log

Require exit zero and eleven clean built-in axiom audits with no
`sorryAx`. This source is the star-forest and degree-averaging layer
only. It does not claim verification of the diameter-four theorem.
