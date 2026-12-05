# Stable Sumner coverage at opposite degree \(n-11\)

**Theorem.** For every \(n\ge21\), an oriented tree on \(n\) vertices is \((2n-3)\)-unavoidable if some leaf's parent has at least \(n-11\) incident arcs opposite to the leaf edge. There are exactly 1,423,474 such classes at every order \(n\ge21\), modulo oriented isomorphism and global reversal. The overlapping \(n-10\) cutoff is separately verified for every order from 15.

## Exact order-21 base

The [\(n-10\) proof](sumner-stable-n-minus-ten.md) already covers the 276,863 classes of order 21 with maximum eligible opposite degree at least 11. In the new strict-degree-ten sector, the degree-sum argument gives a unique eligible center. Normalize the 10 arcs opposite the chosen leaf edge inward, reserving one outward singleton. When both directions have ten arcs the tree is the balanced star, and both choices have the same normalized word. All branch multisets have branch order at most ten. The normalized rooted-word generator visits each pair of branch multisets once, so it needs no table of previously seen keys. It verified the highest eligible degree on every emitted literal tree. The separate stable product derivation in [`sumner-stable-sector-inventory.md`](sumner-stable-sector-inventory.md) gives 1,146,611 strict-degree-ten classes and reproduces the total.

| Order-21 certificate | Strict-degree-ten classes | Tree/pattern comparisons |
|---|---:|---:|
| Directed spine through the eligible center | 1,082,551 | — |
| Adaptive central block of width 3 | 63,994 | 127,988 |
| Width 4 | 62 | 248 |
| Width 5 | 2 | 34 |
| Width 6 | 1 | 108 |
| Width 8 | 1 | 25,096 |
| Total | 1,146,611 | 153,474 |

The direct verifier checks the selected path and the original feedback-neighbor inequalities separately from the finder. Each adaptive certificate fixes an exterior split and permits a different connected core injection containing the eligible center in each allowed ordered tournament. The verifier rebuilds all off-core branch components, checks injectivity and every core arc, and checks the integer feedback deadlines. The ordered pattern rosters agree with a second maximum-score computation; the pinned [ordered atlas](https://github.com/derekblair/math-proofs/blob/9eb3c11294583b8e213e8186358bd165584cec68/research/sumner-median-block-atlas-eight-nine/PROOF.md) describes the actual-feedback inequality, two-boundary recurrence and independent half-split score check. The one width-eight case uses \((L,h,R)=(26,8,5)\), with a checked placement for each of the 25,096 maximum-forward ordered patterns. The streaming base was run from scratch. The width-eight replay was run on its exact literal residue and repeated in a smoke test of the packaged script.

The last literal is the reversal of a four-center windmill with outgoing private-leaf demands \((9,2,2,2)\), plus one incoming private leaf at the nine-leaf center. A separate degree-and-Hall argument proves this shape at host 39 and works uniformly as the large spoke grows. In fact it proves the same \(2n-3\) bound for arbitrary positive outgoing demands and any even number of at least four centers, with an incoming private leaf at a specified center. See [`sumner-windmill-private-inleaf.md`](sumner-windmill-private-inleaf.md).

## Extension to every larger order

Fix the deficit \(s=n-d\le11\). At order \(n\ge21\), \(2d>n-2\) gives a unique witnessing center by the tree degree sum, and its dominant sign is intrinsic apart from the balanced star at order 21, where either sign gives the same reversal class. At most \(s-2\le9\) dominant branches can be nonsingletons. Removing a dominant singleton from an order above 21 preserves the deficit and the opposite witness at the nonleaf parent. The degree-sum inequality still precludes another maximum witness. Repeating gives the order-21 base, and reversing the deletion is insertion at the distinguished center of a dominant singleton.

Every verified direct path or adaptive core contains the distinguished center. A width-eight core meets at most seven dominant branches and a directed path at most one. At least one dominant off-core branch therefore supplies a job at that same central position and direction. The new leaf has size one and no branch-seat surplus, so its deadline offset is no greater than that of this existing job. Insert it in the sorted exterior queue after a job with at least its offset. Every old prefix increases its width requirement by at most two, and the new prefix is bounded by the old predecessor's requirement plus two. The other side and central pattern stay the same. Each insertion therefore costs at most two additional host vertices. The argument applies both to the direct feedback and exact central feedback schedules.

Replays are at [`sumner-stable-n-minus-eleven-replay.js`](sumner-stable-n-minus-eleven-replay.js) and [`sumner-stable-n-minus-ten-replay.js`](sumner-stable-n-minus-ten-replay.js). The [published draft preceding family](https://github.com/derekblair/math-proofs/blob/9eb3c11294583b8e213e8186358bd165584cec68/research/sumner-stable-n-minus-nine/PROOF.md) provides the underlying branch-seat and median-order lemmas. The new literal verification is exact JavaScript and the transfer is written.
