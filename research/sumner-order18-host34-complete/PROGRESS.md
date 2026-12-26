# Order-18 host34 continuation

This is a staged computation, not a complete embedding theorem. The target is each oriented 18-vertex tree in each 34-vertex tournament, with order17/host32 as largest proper branch cap. Each result and residual count must be checked before claiming a stratum.

## Exhaustion and soundness

Even-order underlying trees have either one centroid with every component of order at most eight, or two centroids separated by an edge with both rooted halves of order nine. The new generator exactly enumerates these disjoint alternatives using rooted multisets and an unordered pair of halves. The independent Python checker validates all 123,867 output shapes for order, tree property, actual leaves, and no duplication by tree-center AHU keys (a different invariant than the generator’s centroid), with per-stratum cardinalities matching the independent bivariate generating-function census.

For 2–7 leaves use pinned weighted reroot proof (#249, 35dc59607c93851b26079e444b988eeeb6b290ce): floor(3(18+L)/2)−3≤34. For all signed stars use induced set average argument from the order17 proof, with d+r=17 and threshold 34. For 8–16 leaves, the generator enumerates all internal-edge signs after fixing the first sign modulo reversal, and all leaf-parent inward multiplicities. Mask counts include automorphism aliases; the adaptive stage additionally normalizes via signed AHU and reversal. Distinct shape indices cannot become isomorphic. Independent acceptance census counts reversal isotypes, not these joined labels.

The host-n embedding criteria, exact heart gamma recurrence and signed median deadline proofs are in the pinned order17 draft. For order18 gamma is tested at threshold 34−(17+L) and the argument is unchanged. The weighted L8 starting screen W≥5 is subsumed by the stronger exact minimizing gamma test via the same weighted reroot estimate. Every proper job has order ≤17, with caps as in CAPS.md. Standard all-but-leaves trim requires reverse order: with r leaves still withheld, exactly 18−r occupied vertices, and a known opposite-direction incident embedded neighbour saves one blockage. Thus at least 18−r−s known opposite neighbours suffice when compatible semidegree is ≥s. Host34 score DP uses total 561, 34-bit degree support, and near-regular shortcut exactly degrees 16 and 17. No assumption that a necessary Landau condition is sufficient is needed to discard impossible degrees.

The adaptive kernel is unchanged and its byte hash checked; the driver changes tree length, the capacity arrays and actual host, not the median-window model geometry. Recompile without NDEBUG: input reads are performed inside assertions inherited from the anchor. An adaptive count with zero open is needed for a full residual proof, or further passes must cover its exact leftovers.

No Lean, no remote writes, no general Sumner or priority claim.

An independent Python Euler-product census runs with
`python3 independent-signed-census.py`: underlying 123,867, oriented
5,702,001,435, reversal-fixed 44,947, reversal classes 2,851,023,191.
At even order no vertex-rooted tree can be reversal-fixed (pairing
opposite edge signs pairs equal-order planted types and the root
consumes one vertex). A reversed arc-rooted type is fixed exactly
when the two halves are reverses; an incidence-rooted type never is.
