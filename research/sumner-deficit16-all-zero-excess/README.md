# Complete deficit-sixteen leaf-parent theorem
For each integer n≥30, let T be an oriented tree on n vertices. Suppose T has a leaf whose parent has at least n−16 incident arcs oriented opposite to the leaf edge. Then every tournament on 2n−3 vertices contains T. The separate finite inventory counts 5,536,584,069 reversal classes at each stable order n≥31, and 5,536,584,066 at n=30. This is a restricted computer-assisted theorem, not the unrestricted Sumner conjecture, a Lean proof, or a priority claim.

## Exhaustive join
The [pinned preceding proof](https://github.com/derekblair/math-proofs/pull/234/commits/64fb09218ee28fe9c916328944b0af4567f8df94) leaves at most 2,340,535 raw words, all with zero incoming excess. Keep the reserved outward singleton separate in the shape notation. The preceding exhaustive outward histogram and each packet's exact native/literal counts identify the same disjoint shape classes:

| Packet | Shapes | Raw residual words | Actual host-59 adaptive cases |
|---|---|---:|---:|
| [Seven shapes](TEXT/seven/PROOF-NOTES.md) | 4+10; 1+6+7; 1+5+8; 2+6+6; 1+1+6+6; 4+4+6; 4+5+5 | 910,813 | 333,413 |
| [Four other multi-branch shapes](TEXT/four/PROOF-NOTES.md) | 5+9; 6+8; 7+7; 1+13 | 1,109,162 | 538,767 |
| [Single order-14 branch](TEXT/single/PROOF.md) | 14 | 320,560 | 320,560 |
| Total | All twelve shape classes | 2,340,535 | 1,192,740 |

For the first two packets, the rest pass refined direct tests. The single-branch packet identifies its entire failure set by exhaustive canonical rooted enumeration and tests all failures on host 59. Each packet proves its stable upward step: the rooted center persists, an exterior incoming singleton remains, and adding a same-site incoming unit consumes at most two extra left seats without changing the core or right lane. Thus every raw word left by the pinned proof is certified. No inference about the whole class is made by confusing raw words with distinct tree isomorphism classes.

The [independent order-30 multi-branch complement](TEXT/multi30/DESCENT.md) descends the multi-branch proof while solving 1,730 exceptional host-57 inputs directly. The [separate order-30 sole-order14 packet](TEXT/single30/PROOF.md) proves the transfer of the conservative direct certificates and independently solves all 320,560 remaining literal inputs at actual host 57. The combined order-30 count is 5,536,263,506 + 320,560 = 5,536,584,066, exhausting the finite inventory. The stable theorem does not imply this finite claim by downward monotonicity. The separate [order-29 multi-branch packet](TEXT/multi29/DESCENT.md) gives a partial lower bound 4,890,425,735 of 5,536,584,033; it does not apply the higher inward coverage available only from order 30.

## Replay
Run `sh replay.sh` (or supply one of `seven`, `four`, `single`, `multi30`, `single30`, or `multi29` as its only argument). This decodes the packed exact source, verifies each archive and member hash, and executes its independently written replay. Full replays require time and temporary disk space; there is no dependency on a hosted solver or private workspace. Proof notes and wrapper manifests are visible directly in this directory.
