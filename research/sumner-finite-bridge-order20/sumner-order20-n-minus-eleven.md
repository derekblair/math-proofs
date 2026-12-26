# Closing the order-20 gap at opposite degree \(n-11\)

The [order-21 base and insertion theorem](https://github.com/derekblair/math-proofs/blob/48b84192c653e2735b9796b18cf4adc73b1e9617/research/sumner-stable-n-minus-eleven/sumner-stable-n-minus-eleven.md) proves the \(n-11\) leaf-parent opposite-degree cutoff at host \(2n-3\) for every \(n\ge21\). The \(n-10\) theorem covers every order at least 15, in particular all degree-at-least-ten classes at order 20. The only additional finite sector for an \(n\ge20\) result is exact opposite degree nine at order 20.

**Result.** Every order-20 class with maximum eligible opposite degree nine is 37-unavoidable. The exact count is 1,146,608. Thus all 1,423,471 classes of degree at least nine are 37-unavoidable, and the \(n-11\) theorem starts at order 20.

## Why this sector differs from the stable count by three

At a chosen eligible center, normalize the nine distinguished arcs inward and reserve one outward singleton. The ordinary rooted branch multiset construction still emits the stable product count 1,146,611, because there are only nine residual vertices and at most nine inward slots can need nonsingletons. The raw list has three excess entries.

If a second eligible sign occurs at the same center, its two directed degrees are at least nine. Degrees \(9,10\) give the mixed star, whose opposite-degree maximum is ten. Exactly one raw entry is excluded for that reason. Degrees \(9,9\) give a center of degree 18 with one size-two branch. The branch can point inward or outward at the center and has two orientations of its own inner edge. Reversing all arcs pairs the two normalized sign choices, once for each inner-edge orientation. These are exactly the two repeated entries.

Two different eligible centers, if present, each have degree at least ten. The sum \(\sum(\deg v-1)=18\) forces exactly two degree-ten centers, adjacent, and all other vertices leaves. Each has one opposite-direction leaf, so their shared edge is in both dominant groups. After reversal and exchange of the centers their normalized rooted branch words coincide. This case creates no additional duplicate raw entries.

The generator therefore discards raw trees with maximum degree above nine. When the eligible center/sign pair is unique, its normalized rooted word is intrinsic. Only when there is more than one eligible pair does the verifier retain and compare the exact minimum word over all roots and both orientations. The separate parent-leaf multiset recurrence agrees on the strict count, including the three corrections.

## Exact certificates

| Route | Classes | Tree/pattern checks |
|---|---:|---:|
| Directed spine | 1,079,247 | — |
| Adaptive widths 3 through 6 | 67,359 | 143,033 |
| Adaptive width 7 | 1 | 1,343 |
| Adaptive width 8 | 1 | 25,096 |
| Total | 1,146,608 | 169,472 |

The width-seven split is \((16,7,14)\); the width-eight split is \((24,8,5)\). The latter is also the reversal of a four-center sink windmill with positive private out-leaf demands \((8,2,2,2)\) and a private in-leaf at the first center. The independent degree-and-Hall proof at [private-inleaf windmill proof](https://github.com/derekblair/math-proofs/blob/48b84192c653e2735b9796b18cf4adc73b1e9617/research/sumner-stable-n-minus-eleven/sumner-windmill-private-inleaf.md) applies directly.

Each split is fixed per tree. An exact maximum-forward model roster determines the possible ordered central patterns. The verifier reconstructs each connected core injection, every omitted branch and the feedback-neighbor widths, independently of search decisions that select the receipt. The finite run through width six streamed its census from scratch. The two wider receipts were then fully checked on their exact residual keys. Runnable packet in [`sumner-order20-n-minus-eleven-replay.js`](sumner-order20-n-minus-eleven-replay.js). The literal verification is JavaScript and the surrounding combinatorial proof is written.

The packaged order-20 runner completed from scratch on 2026-11-30 and reproduced every row above, including both exact wider receipts and all 169,472 adaptive comparisons.
