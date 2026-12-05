# Distance 158: rank-five seven-cuts of centered weight 80 are excluded

This continues the weight-136, rank-eight, 23-point residue of Lou–Xu–Wang Open Problem 1. The preceding weight-80 report excludes 16 corrections. The signed moment budget and the earlier minimum-cut reductions leave correction counts 18 and 20. The exact replay here excludes both. Together with the weight-68, 92 and 104 exclusions, this leaves only rank four, centered weight 56, at distance 158 in this particular residue.

## Exhaustive test

Use the already checked linear equivalence of all twenty normalized signed centered weight-80 base charts to the representative with extra point 3 of sign −1. Its centered peak is −48. On the two halves of the radical cut, let $U,V$ be the Walsh transforms of the signed projected corrections, with $U$ corresponding to the support half. Ordinary phase forces both half XOR sums to vanish, $U\equiv2\pmod4$ and $V\equiv0\pmod4$. The peak and signed palette leave $U(0)+V(0)\in\{-10,-14,-18\}$. Upper paired capacity for $q$ actual support-zero corrections and $e$ there on the ordinary side is $Z-O+e\ge2k-24+4q$, with $q\le20-k$; $Z$ is the ordinary-side zero-pool capacity and $O=k-B$ the ordinary count.

Fix the shorter half's projected signed masses and occupancies. The forward solver fills the other half by Walsh inversion and exact pair menus; the backward solver does the symmetric step with signed mate equations. Reconstruct actual sites with the corresponding interior or transverse lift, then test the rank-six condition and remaining scalar constraints. Signed low symmetries, affine shears and changes of high basis retain original exact representatives; every retained opposite mean is checked, not just sampled. Extra modes beyond the signed moment budget are harmless and are included in the replay.

The original terminal counts across 44 scopes were 891,044 low rows, 269,305,487 complete site lifts reported by the two lift checkers, and 180,390 pinned rows. Exact signed affine compression leaves 46,946 representatives. The 68 nonempty shard runs performed 49,102 exact opposite-mean tests and found zero survivors.

Replay: decode `w136-m23-min7-r5-u80-upper-complete-0003.tar.gz.b64`, extract to an empty directory, then run `bash replay.sh` there using Python 3 and a C++20 compiler. This is a restricted, computer-assisted exclusion, not a Lean certificate, not a resolution of distance 158 in this residue, and not a solution of the original open problem. Distance 156 and larger correction-set sizes are not addressed.
