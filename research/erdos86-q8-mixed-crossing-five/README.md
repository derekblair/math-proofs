# Mixed (8,16) E41 cases: no coordinate split with five crossings

The [small-split calculation](SmallSplits.md) rules out one and
three crossings for arbitrary signings with 41 even squares and the
specified mixed boundary weights. It also rules out the weight-16
projected code shift for seven crossings. The five-crossing
calculation enumerates 223 states; the 188 with a seven-toggle
repair are excluded by the
[short-repair result](../erdos86-q8-e41-mixed-short-repair/PROOF.md).
The [remaining exact five-crossing check](FiveCrossings.md) covers
the 32 nine-toggle repair shapes and refutes every feasible local
halo model for a square-free graph with 683 retained edges.

Thus a 683-edge candidate in this exact mixed class must cross
at least seven even squares on every axis. Every crossing count
is odd, and the directional total is 82, so some axis has seven
or nine crossings. This does not exclude the remaining seven-
or nine-crossing cases or settle the unrestricted maximum.
Neither packet is Lean-verified.

`bash REPLAY.sh` checks the exact sources and reruns both finite
calculations using C++17, Node.js and Python 3 with NumPy.
