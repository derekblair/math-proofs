# Stable Sumner coverage at opposite degree \(n-9\)

**Theorem.** For every \(n\ge15\), every order-\(n\) oriented tree with a leaf whose parent has at least \(n-9\) neighbors in the opposite direction is \((2n-3)\)-unavoidable. This sector has 54,201 classes at order 15, 54,227 at order 16, and exactly 54,230 at every order \(n\ge17\), up to isomorphism and global reversal. Finite replays for orders 15–17 and a written insertion argument give the result.

## Bijection with a finite base corpus

Write \(d\) for the maximum eligible opposite degree and \(s=n-d\le9\). A vertex witnessing \(d\) has undirected degree at least \(d+1\). As \(2d>n-2\) when \(n\ge17\), the tree degree sum gives a unique such vertex. Call the \(d\)-edge direction dominant. It is larger than the other direction unless \(n=17,d=8\) and the tree is the balanced star. In that case the two signs are equivalent modulo reversal. At most \(s-2\le7\) dominant branches have more than one vertex, so a dominant leaf exists. Delete it to step from order \(n+1\) down to \(n\ge17\). The eligible degree decreases by one, since the center stays nonleaf, its opposite leaf remains, and the degree-sum argument forbids another vertex with equal or larger new opposite degree. The inverse inserts a dominant leaf at the unique center. This gives a bijection and preserves \(s\).

The order-17 enumeration constructs all possible rooted child-branch multisets under this unique center. With one opposite singleton fixed, the total-size condition forces every rooted branch to have at most eight vertices. Reversal makes the dominant arcs inward in the representation. Both the explicit rooted-word census and the independent degree recurrence give 43,504 classes of degree eight and 10,726 above it, with 54,230 in total.

## Two certificate types and one extension argument

The spine finder tests all directed paths through the distinguished center. It checks every selected path and every original neighbor inequality. It certifies 53,751 classes at host 31, with bound counts 49, 788, 3,857, 14,239, 19,261, and 15,557 at host orders 26 through 31 respectively.

For the 479 other classes take a three-position contiguous central block of a global median order. Its only two possible ordered patterns are transitive and cyclic, each with forward consecutive arcs, verified separately by maximum-score computation. Fix the outside split for the given tree and allow its connected core and literal injection into the three-position pattern to depend on the pattern. The core always contains the distinguished center. For each case the independent verifier reconstructs the omitted branch components from adjacency, checks the core arcs and injection, and checks the actual median feedback deadlines. The split \((L,3,R)\) equals \((27,3,1)\) for 462 classes and \((28,3,0)\) for 17. The verifier checks 958 tree/pattern pairs.

For either certificate, inserting one dominant leaf leaves the block and all chosen placements fixed and adds one unit job to the dominant exterior interval. The job has no branch-seat surplus. At most two dominant branches can meet a three-position embedded core, or at most one can meet a directed path through the center. As \(d\ge8\), another branch at the same center remains in the same exterior interval. Its deadline offset is at least that of the new singleton, since it has the identical central position and arc direction and a nonnegative branch-seat surplus. Sorting by decreasing offset and placing the new job after some such job increases any old prefix requirement by at most two, and bounds the new prefix by that of its predecessor plus two. Increasing that exterior interval by two is sufficient. Keep the other interval fixed. The ordered central pattern and the feedback width on that side are unchanged. Repeating proves the result for every order above 17.

## Separate exact checks at 15 and 16

For both smaller orders the same solver exhausts the rooted words with an eligible center of opposite degree at least \(n-9\), retaining a canonical key after all roots and reversal. There can be multiple eligible center choices at these orders, so the distinct key count and its separate degree-recursion check are needed. The first literal representative is sufficient to verify its embedding. The totals are below, and every row is complete for its stated degree sector. Each adaptive result starts from a fixed exterior split and is verified over all ordered median patterns at its width.

| Tree order | Host | Classes | Directed spine | Adaptive | Adaptive tree/pattern checks |
|---:|---:|---:|---:|---:|---:|
| 15 | 27 | 54,201 | 52,780 | 1,421 | 4,782 |
| 16 | 29 | 54,227 | 53,748 | 479 | 1,159 |
| 17 | 31 | 54,230 | 53,751 | 479 | 958 |

The replay at `node replay.js` accepts any of 15, 16 and 17 as order arguments and defaults to all three. It verifies two independent maximum-forward pattern enumerations through width six. The literal roster counts agree with the separate recurrence in [the separate recurrence](INVENTORY.md).

The branch and median-order rules are inherited from the [pinned prior branch audit](https://github.com/derekblair/math-proofs/blob/e26c62eea7f0f8363446df207c069d25cc040798/research/sumner-order14-complete/PRIOR.md) and [connected-core proof](https://github.com/derekblair/math-proofs/blob/e26c62eea7f0f8363446df207c069d25cc040798/research/sumner-order14-complete/CORE-PROOF.md). This extends through all orders in the specified sector and uses no larger-order Sumner theorem. The census and transfer are not Lean-formalized.
