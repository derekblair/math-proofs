# Q8: the full 41-even-square, both-weight-eight slice has no 683-edge candidate

Suppose a subgraph of Q8 is square-free, has 683 retained edges and exactly 41 even squares, and both signed diagonal defect graphs have eight odd-degree vertices. The earlier codeword classification gives two unique anchors of opposite parity. Hence their distance is 1, 3, 5, or 7. Every distance is now excluded.

- [Distance 1](../erdos86-q8-adjacent-anchor-closure/PROOF.md) and [distance 3](../erdos86-q8-distance-three-anchor-closure/README.md) are excluded by earlier proof packets in this PR.
- [Distance 5](DISTANCE-5.md) combines active and inactive axis bounds, exact geometry, and the pinned ordinary seven-edge repair theorem.
- [Distance 7](DISTANCE-7.md) is impossible for any signing at the stated defect and boundary weights: every active axis needs at least 11 crossings and the inactive axis at least 7, exceeding the total directional incidence 82.

This is not a general upper bound of 682, a proof for all 41-even-square cases, or a Lean result. Different odd-degree boundary weights or even-square totals are outside its scope. Run `bash REPLAY.sh` with Python 3 and a C++17 compiler for the two new distance classes; the preceding classes have separate commands.
