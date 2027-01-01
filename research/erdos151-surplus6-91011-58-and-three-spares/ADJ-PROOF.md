# No surviving (9,10,11) core when its degree-ten/eleven exceptions are adjacent

Use the precise hypotheses, word ordering and exact algorithm in the 41-status checkpoint with manifest SHA-256 `a42274da4bab7e52694105c85834aa1324a02c1561b31ca275c532aca3353a10`. This sidecar excludes every word whose third symbol is nonzero, i.e. whose degree-ten and degree-eleven exceptional vertices are F-adjacent. It does not claim that they are ambient-adjacent or not, or exclude the remaining whole degree profile.

Of the 48 such words, only these ten survive that checkpoint's high skeleton census:
```
002 022 032 003 303 013 023 323 033 233
```
They have 125 normalized raw skeletons; the local high-chart gate returns 38 of these. Both independently ordered packet injectors exhaust all ten and emit exactly empty signed seed sets, so no final completion branch is required. The same run replays the positive Fano flag completion fixture in both modes. Exact comparison of the signed sets is performed before hashing. The error-free full ten-mask run took roughly 33 seconds wall under Node v24.22.3, almost entirely atlas generation. The roster checker independently recovers the exact raw counts.

Consequently, with the first archive alone plus this sidecar, 51 of the 64 exact typed words are excluded; 13 remain outside these packets:
```
300 010 110 210 310 020 120 220 320 030 130 230 330
```
All remaining words have the degree-ten and degree-eleven exceptions F-nonadjacent. This is a written and exact finite reduction, not an end-to-end Lean result or a proof of the whole profile.

For replay, stage the immutable upstream `control.js` and `roster.js` beside the new files. Their exact hashes are verified by the included script. The upstream high skeleton census must also be replayed to confirm that all other 38 adjacent words have no local skeleton; those words are not passed to the packet stage again here.
