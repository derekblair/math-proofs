# Stable Sumner coverage at opposite degree n−12

**Theorem.** For every n≥23, every oriented n-tree with a leaf whose parent has at least n−12 arcs opposite to that leaf edge embeds in every tournament on 2n−3 vertices. There are exactly 7,365,652 qualifying classes at each such order, modulo oriented isomorphism and global reversal. The proof combines a written transfer with the complete finite order-23 base certificates below. No claim is made for n=22, any lower degree, Lean formalization, or the unrestricted conjecture.

## Exact class roster

The [previous n−11 family](https://github.com/derekblair/math-proofs/blob/b58f544421b5d51437d249a72925f51f36c3be41/research/sumner-stable-n-minus-eleven/sumner-stable-n-minus-eleven.md) covers 1,423,474 higher-degree classes at n=23 and at every larger order. The new base is order 23, maximum opposite leaf-parent degree d=11, and host order 43. The degree sum gives a unique witnessing center, since two would contribute at least 22 to the tree degree excess 21. Normalize the eleven arcs inward and reserve an outward singleton; the only sign tie is the balanced star. The remaining 10 vertices populate the interior of the inward branch forest and the residual outward forest. All signed rooted branch shapes have order at most 11, and their unordered multisets are duplicate-free by recursively encoding the signed rooted children. At least one inward singleton also exists.

For a given outward forest order t, chosen inward nonsingleton types spend 11−t of the extra vertices and the nonreserved outward forest spends t−1. The product of the two corresponding coefficients, independently evaluated by an integer log-derivative recurrence in `inventory.py`, therefore checks each shard:
| t | exact classes |
|---:|---:|
| 1 | 3,366,058 |
| 2 | 654,628 |
| 3 | 384,915 |
| 4 | 253,380 |
| 5 | 197,847 |
| 6 | 163,520 |
| 7 | 149,526 |
| 8 | 139,788 |
| 9 | 148,300 |
| 10 | 141,356 |
| 11 | 342,860 |
| total | 5,942,178 |

Together the sectors give 7,365,652 classes modulo isomorphism and simultaneous reversal at every stable order.

## Checked certificate mechanism and transfer

The base generator adapts the [pinned complete n−11 replay](https://github.com/derekblair/math-proofs/blob/b58f544421b5d51437d249a72925f51f36c3be41/research/sumner-stable-n-minus-eleven/sumner-stable-n-minus-eleven-replay.js) from strict order-21/d=10 to strict order-23/d=11, increasing the maximum branch size from 10 to 11. Every chosen direct path is checked for literal arcs, center containment, and the old feedback inequalities. Adaptive checks preserve the old method: the exterior split is fixed before seeing the central pattern, a connected core injection containing the center is assigned on each maximum-forward ordered pattern, and a separate verifier rebuilds off-core branches and verifies the actual feedback deadlines. The score atlas is exactly cross-checked by the half-split method. At t=11 an accumulated outward forest order can exceed the JavaScript variadic call limit, so the replay pushes list items one at a time; the iteration order and emitted forest lists are unchanged.

For a higher-order strict-deficit-12 tree, with d=n−12≥11, the center is again unique. At most 10 of the dominant branches can be nonsingletons, since an opposite singleton is reserved. Delete a dominant singleton to arrive at the previous order with the same deficit, iterating to n=23. The deleted singleton is interchangeable with all other dominant singletons, and the two choices at the base balanced star agree after full reversal. This proves the stable roster bijection. Conversely, preserving the old directed spine or any exact adaptive core of order at most 11, some dominant off-core branch at the center remains: a directed spine meets at most one dominant branch, and such an adaptive core meets at most 10. The new singleton has offset no greater than that old job's, because the central position and direction are the same and its branch-seat surplus is zero. In decreasing-offset order insert the new job after the last old job with at least its offset. The new prefix needs at most predecessor width+2, and every old prefix grows by at most 2. Enlarging that exterior by 2 preserves validity simultaneously for every central pattern and leaves the other side unchanged. This extends base certificates with core width at most 11.

## Complete finite base receipt

All eight shard receipts agree with the independently computed bin counts. Of 5,942,178 strict classes, 5,478,438 pass the directed-spine verifier and 463,740 pass the adaptive checker. There are no uncovered classes. The full-adaptive counts are:

| Central width | Classes | Exact tree/pattern comparisons |
|---:|---:|---:|
| 3 | 462,892 | 925,784 |
| 4 | 813 | 3,252 |
| 5 | 26 | 442 |
| 6 | 8 | 864 |
| 8 | 1 | 25,096 |
| total | 463,740 | 955,438 |

The single class not certified at width at most six has split (30,8,5), with a concrete injection and feedback deadlines checked on every one of 25,096 ordered central patterns. The same literal is the reversal of the four-center private-inleaf Hall windmill with demands (10,2,2,3), as independently matched by `literal-windmill.py`. This also gives a written proof for that case and its entire insertion family, independently of the width-eight computation.

## Replay

Run `./replay-full.sh --fresh` for a fresh complete base and final gate, or `./replay-full.sh` to resume existing bounded shards and recheck wider certificates.  `join.py` rejects mismatched sector counts or duplicate residue keys, and explicitly reports pending shards. `./wide-residue.sh 8` tries widths seven and eight on every shallow residue. `literal-windmill.py` is an independent construction for a witnessed special residue; the even-center [private-inleaf windmill theorem](https://github.com/derekblair/math-proofs/blob/b58f544421b5d51437d249a72925f51f36c3be41/research/sumner-stable-n-minus-eleven/sumner-windmill-private-inleaf.md) covers its entire singleton insertion family as well. No remote operation is required or performed by a replay.
