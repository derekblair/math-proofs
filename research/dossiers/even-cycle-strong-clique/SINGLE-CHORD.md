# A one-edge construction at the even-cycle strong-clique boundary

For every integer k ≥ 3, put d = 2k−2. Start with K_{d,k−1} on sides A and B. Choose two distinct vertices u,v in A. Add the single edge uv. Attach k−2 private pendant edges to each of u and v.

The maximum degree is exactly d: the vertices of B have degree d, and u,v each have k−1 base neighbors, one added core neighbor, and k−2 leaves. All other vertices have degree at most d. The graph has

    d(k−1) + 1 + 2(k−2) = kd−1

edges, and all its edges form a strong clique. Two base edges use the complete bipartite adjacency. A pendant edge at either hub is linked to any base edge through the latter's B endpoint. Pendants at distinct hubs are linked by uv. The edge uv meets all pendants and is linked to every base edge via its B endpoint.

No simple cycle contains a pendant vertex. In the remaining graph every edge except uv crosses the bipartition. A simple cycle that contains uv uses it exactly once, hence has an even number of crossing edges and odd length. An even cycle therefore lies in the base graph, which has only k−1 vertices on side B. In particular the graph has no C_{2k}.

At d = 2k−2 the expression in [Cames van Batenburg–Kang–Pirot Conjecture 7](https://arxiv.org/html/1903.06087#S1) is (2k−1)(k−1), which is k−2 less than kd−1. The conjecture as printed is false at its stated sharpness boundary for all k ≥ 3. This does not address a reformulation starting at 2k−1, or sufficiently large degree. The theorem here is a lower bound, not a claim of global optimality.

More generally, for d ≥ k and k ≥ 3, add d−k leaves per hub. The same construction has (k+1)d−2k+1 edges, triangle edges allowed, and maximum degree d. At d = 2k−1 it also attains the conjectured target, and for d ≥ 2k it is strictly below it. A distinct triangle-free two-hub construction yields kd−1 at d ≥ 2k−2 and the same boundary gap.

Lean verifies the full parametric counterexample in `OneChordCounterexample.lean` as `OneChordFamily.boundary_counterexample`. It also checks a concrete C10-free graph of maximum degree 8 with exactly 39 edges, all strong, against the predicted 36. Independent review checked the cycle obstruction, count, and comparison. The literature search located the stated conjecture and later threshold versions, but no priority claim is made.

## Replay

Run `lean OneChordCounterexample.lean` with Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` on the Lean import path. There is no enumeration over values of k in the general theorem. It uses the standard Lean axioms only. The exact source was checked with `lean --stdin`; separate-module compilation is not needed.
