# Closing the order-22 gap at opposite degree n−12

**Theorem.** For every n≥22, every oriented n-vertex tree with a leaf whose parent has at least n−12 arcs in the opposite direction to that leaf edge embeds in every tournament on 2n−3 vertices. At n=22 there are exactly 7,365,649 qualifying classes, modulo oriented isomorphism and reversal; at every n≥23 the stable count is 7,365,652. This does not assert an order-21 result, a smaller opposite-degree threshold, a Lean proof, or the unrestricted conjecture.

The pinned [stable n−12 proof](https://github.com/derekblair/math-proofs/blob/48b84192c653e2735b9796b18cf4adc73b1e9617/research/sumner-stable-n-minus-twelve/PROOF.md) already covers n≥23. At n=22 the pinned [n−11 proof](https://github.com/derekblair/math-proofs/blob/48b84192c653e2735b9796b18cf4adc73b1e9617/research/sumner-stable-n-minus-eleven/sumner-stable-n-minus-eleven.md) covers the 1,423,474 classes of opposite degree at least eleven. The new finite task is the exact-degree-ten cohort, at host order 41.

## Enumeration immediately before stability

At an eligible center normalize its ten distinguished arcs to point inward and reserve an outward singleton leaf. The remaining ten vertices go into the interiors of the inward branches and into residual outward branches. The stable branch product coefficient at deficit twelve therefore still counts all 5,942,178 raw normalized words: ten excess vertices need at most ten nonsingleton inward slots, and all rooted branch orders are at most eleven. The branch recurrences choose nondecreasing rooted typed multisets, so each such rooted normalized word is enumerated once. The eight shard sizes agree with independently computed product coefficients, including the four congruence slices of outward order one.

The three excess records are accounted for as follows:

- The mixed star with directed degrees ten and eleven at its center. It is the only possible raw word of larger maximum: a distinct second vertex of opposite degree at least eleven would use degree-sum contributions 10+11>20, and the current center can reach eleven on its other side only in the mixed star. The executable removes that one case.
- The two reversal duplicates from a center of directed degrees ten and ten. All 20 top-level branches are singletons except one of order two. The two signs of that branch and the two orientations of its internal edge give four rooted normalized words in two reversal pairs. All four raw words are separately verified by a directed spine, then two are subtracted from the direct count.
- Two different eligible centers do not create a duplicate rooted word: the degree sum forces adjacent degree-eleven centers with only leaves elsewhere, and their shared arc is dominant at both centers. Each has one opposite singleton leaf. Reversal and exchange of these centers give the same normalized word, so its two descriptions were already one raw word.

All other normalization choices are unique. Thus 5,942,178−1−2=5,942,175 strict unrooted classes. A separate parent-leaf multiset recurrence in the order-20 bridge packet also independently counts these exact thresholds. The embedding replay below verifies every nonstar raw normalization, including both choices for the two tied classes; this deliberate redundancy does not leave any representative unchecked.

## Exact host-41 certificates

The executable derives from the byte-matched pinned stable n−12 replay. It checks eligible degree for every raw normalization. A chosen directed path must contain the root; the verifier checks its arcs and the actual feedback-neighbor inequalities. For adaptive cases, the split (L,h,R) is fixed for the given tree. Complete exact maximum-forward central patterns are used to choose center-containing connected core injections. The independent verifier reconstructs omitted branch components from the literal input, verifies injectivity and each core arc, and tests the feedback-neighbor deadlines from the actual central pattern, not just the search receipts. The previously established rootless branch-seat bounds apply because all reservation vertices are suitable neighbors of the attachment vertex. Each atlas is independently cross-checked by the half-split score recurrence. The width-seven and width-eight rosters also agree word-for-word with an independent down-set enumeration in the order-20 bridge packet.

| Route | Strict classes | Tree/pattern comparisons |
|---|---:|---:|
| Directed spine (after the two ties are subtracted) | 5,436,828 | — |
| Adaptive width 3 | 493,527 | 987,054 |
| Adaptive width 4 | 11,084 | 44,336 |
| Adaptive width 5 | 580 | 9,860 |
| Adaptive width 6 | 149 | 16,092 |
| Adaptive width 7 | 5 | 6,715 |
| Adaptive width 8 | 2 | 50,192 |
| Total | 5,942,175 | 1,114,249 |

The five width-seven cases use one split (29,7,5) and four splits (18,7,16), checking all 1,343 ordered patterns for each. The width-eight cases use (26,8,7) and (28,8,5), checking all 25,096 patterns for each. The second is the reversed (9,2,2,3) private-inleaf windmill from the pinned [Hall proof](https://github.com/derekblair/math-proofs/blob/48b84192c653e2735b9796b18cf4adc73b1e9617/research/sumner-stable-n-minus-eleven/sumner-windmill-private-inleaf.md). The first is the reversed (9,2,2,2) windmill with one subdivided spoke and its private incoming leaf, covered by the separate [written Hall proof](SUBDIVIDED-SPOKE-HALL.md). Both literal shape identities are checked independently. No residue remains.

Run `./replay-full.sh --fresh` to regenerate the full cohort independently of saved receipts. Run `./replay-full.sh` to reuse complete exact shard receipts and independently recheck every wider residue and the final accounting. All files are local and the proof dependencies are cited via immutable links. Neither a host census nor a heuristic search alone is used for the mathematical conclusion.
