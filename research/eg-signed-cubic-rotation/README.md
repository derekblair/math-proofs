# Power-of-two cycles from arbitrary signed cubic rotations

Lean theorem `EGRotation.dyadic_of_signed_cubic_rotation` starts with a finite cubic Mathlib graph of girth at least six, a cyclic port order at each vertex, and one arbitrary twist bit per graph edge. No face lists or orientability assumption are supplied. Crossing and corner involutions act on two flags per dart; their composition has cycles that pair freely under reversal. Choosing one orbit from each pair automatically produces the unoriented facial boundaries with exactly two visits to every graph edge. The proof derives nonbacktracking, facial length at least six and the numerical Euler count χ=|V|−|E|+|F|.

If n > 56 max(0, −χ), Lean proves the existence of an actual simple 8- or 16-cycle. The extraction uses only ordinary Lean axioms. The endpoint inherits compiler trust from the prior two finite local atlases. A finite cube control verifies all 4,096 assignments of edge signs, including odd Euler characteristics. The written [switching normalization](GAUGE.md) documents how vertex orientation changes preserve the face count and normalize the twists on a spanning tree, with an independent executable cube check.

The [connection to actual surface embeddings](TOPOLOGY.md), including choosing a topological minimum-genus embedding, is written and is not a Lean theorem here. This is not the full Erdős–Gyárfás conjecture.

Run `LEAN=lean bash replay.sh` with Lean 4.27 and pinned Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900. It uses one Lean worker and prints the separate JavaScript checks before the exact proof replay.
