# Q8: distance-three anchors excluded in the 41-even-square both-weight-eight case

Read [active-axis bounds](ACTIVE.md) first, then the [inactive-axis proof](PROOF.md). The first forces at least 13 crossings on every axis separating the two anchors. The total directional incidence count of 82 then guarantees an axis not separating them with 3, 5, or 7 crossings. In the exact replay on that axis the 97 surviving states all admit explicitly verified ordinary seven-edge repairs, excluded for 683 by the pinned earlier theorem.

The result and the [distance-one exclusion](../erdos86-q8-adjacent-anchor-closure/PROOF.md) apply only when the defect set has 41 even squares and both odd-boundary weights are eight. Distances five and seven in that slice, other defect weights, and the unrestricted 682–683 question remain open. This is not a Lean proof. Run `bash REPLAY.sh` with Python 3, Node.js, C++17 and the dependencies listed in the packets.
