# All five-anchor shapes with four strict comparisons

**Theorem, without an input order cap.** Let five anchors of a finite poset induce exactly four strict comparisons. If deleting the anchors leaves an edgeless undirected Hasse graph, the poset has a balanced pair for the 1/3–2/3 conjecture. Together with the preceding proofs this covers every five-anchor shape with at most four strict comparisons, not all anchor shapes and not the full conjecture.

## Exhaustive shape classification

Label the anchors by a linear extension of their induced order. A strict relation is then a subset of the ten ascending ordered pairs, and transitivity can be checked on all ten increasing triples. The [Lean catalogue](FourShapeCatalogue.lean) checks, by kernel computation, that every transitive four-edge encoding is isomorphic to one of the following forms or its order dual. The independent [Python catalogue](audit_shapes.py) separately checks exact coverage and distinctness up to duality, including that all six rows are valid.

| Code | Strict pairs on labels 0–4 |
|---|---|
| star4 | 01, 02, 03, 04 |
| kfork | 01, 02, 03, 12 |
| starext | 01, 02, 03, 41 |
| chainpair | 01, 02, 12, 34 |
| square | 01, 02, 31, 32 |
| path5 | 01, 02, 31, 34 |

## The same anchor order and cut for both outer families

The [middle-endpoint reduction](../integrity-six-five-three-relations/README.md) bounds and filters the middle outsiders, and the [outer cut argument](../integrity-six-five-antichain-full/README.md) bounds the total of the two extreme families by 17. Both apply to arbitrary anchor orders: the actual facts used are factorization of outside comparisons through the anchors and the poset's strict majority order in the absence of a balanced pair. Twins and isolated outsiders are handled as in the earlier work. There are at most six middle outsiders after the middle-endpoint filter; this gives the loose normalized order bound 28.

This proof filters more tightly by insisting on a **single** possible anchor-majority order and lower/upper cut for all the signature conditions. For a candidate middle-signature subset, iterate the finitely many linear extensions of the anchor order. Discard a particular anchor order if any two middle signatures with common endpoints are incompatible under the middle blocker condition. For each remaining order put q in 0 through 5, the number of anchors before the last lower outsider (zero when there are none). Assign each lower support to the smaller of q and its first support position (zero-based). Assign upper supports using the reversed order and 5−q. On either side, in an equal-cut group the maximum of the two directed support differences for every pair must be at least two. A pair from unequal groups needs no further cut condition. The actual strong-majority order and actual q of any counterexample satisfy every one of these tests simultaneously.

The implementation keeps a finite bitset of possible common choices (anchor order, q). A new outer support intersects it with the sound allowed set for each pair with an already selected support. Rejection occurs only if the choice set becomes empty. The Lean catalogue verifies the supporting intersection-preservation invariant. [audit_cuts.py](audit_cuts.py) implements the common-cut check differently and exhaustively compares the resulting ordered rows on 18 strata against the unpruned generator, across all six shapes. All 174,448 unpruned rows in those strata agree. [audit_frontier.py](audit_frontier.py) independently confirms exact completeness of the middle-signature orbit masks.

For each first family, the other family still satisfies the [very-good-pair compatibility and optimistic partial-witness filter](../integrity-six-five-two-relations/README.md), with all actual middle witnesses counted. No discarded row is needed for a counterexample.

## Deterministic proof receipts

The C++ evaluator sums exact GMP chambers and tests each incomparable anchor pair; middle intervals are multiplied exactly at common factorial scale. Every anchor miss is then checked by an independent literal ideal DP (predecessor masks, minimum deletion). Counts and their threefold multiples fit in unsigned 128 bits, since the order is at most 28. Ordered input and output are reconciled before checking every exact interval witness. Python independently recomputes chamber totals and oriented counts and selected literal witnesses from the generated posets.

| Shape | Retained rows | Anchor pass | Literal pass | Unresolved |
|---|---:|---:|---:|---:|
| star4 | 27,760,450 | 27,759,853 | 597 | 0 |
| kfork | 3,471,642 | 3,359,302 | 112,340 | 0 |
| starext | 10,812,377 | 10,286,720 | 525,657 | 0 |
| chainpair | 512,118 | 446,786 | 65,332 | 0 |
| square | 4,456,220 | 4,170,382 | 285,838 | 0 |
| path5 | 2,911,148 | 2,874,014 | 37,134 | 0 |
| Total | 49,923,955 | 48,897,057 | 1,026,898 | 0 |

Run [verify.sh](verify.sh) from the pinned Lean project to reproduce the catalogue, audits, full exact census and witness-file digests. Lean verifies the finite anchor shape catalogue and cut-intersection rule, in addition to the supporting lemmas of the previous reports. It does not verify the full C++/Python census in the kernel. The result does not claim first-publication priority.
