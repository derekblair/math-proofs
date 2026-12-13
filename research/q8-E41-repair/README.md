# Q8: exact repair-radius upper bound for 41 parity defects

A square cocycle with 41 defective squares in Q8 can be repaired by toggling at most 13 edges. If one coordinate lies in exactly nine defective squares, at most 11 suffice. Both bounds use exact small-cube syndrome BFS and an integer split-and-glue recurrence; no assumption about the degree sequence or an initial graph signing is needed. These are upper bounds, not sharpness claims.

In particular a 683-edge candidate with exactly 41 even squares repairs to an odd-square graph with at least 670 edges, or at least 672 with a nine-crossing coordinate. This does not force the repaired graph to have 682 edges and does not resolve the [published 682–683 range](https://arxiv.org/abs/2611.27284v2).

Source SHA-256: `e0e2d55e3e2918a41d8de28cabc48bb8945a22434cbd06336d72213f165adee1`. Extract and run `sha256sum -c SOURCE.sha256` and `bash replay.sh`. The replay checks the exact recurrence, 840 cross-dimension literal repairs, and 96 literal Q8 weight-41 instances. Not Lean-verified.
