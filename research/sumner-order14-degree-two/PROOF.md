# Unconditional 26-unavoidability of all strict opposite-degree-two order-14 trees

**Theorem.** Every order-14 oriented tree whose maximum leaf-parent opposite degree is exactly two embeds in every tournament on 26 vertices. The finite census has 2,320,706 classes under oriented isomorphism and global reversal. Combined disjointly with the independently certified 1,203,922 classes of higher eligible degree, this gives 3,524,628 classes at 26. This theorem does not include maximum opposite degree zero or one and does not claim all order 14. No order-13 or Mat assumption, priority, exact optimal threshold, or Lean verification is used.

## Complete roster and principal counts

The roster is described in ROSTER.md. Choose, possibly after reversing all arcs, one outgoing singleton leaf of p for which p has precisely two inward neighbors. Its two inward branches total 13−s, and the other outward branches total s−1. The code exhausts the signed rooted branch multisets (max order 11) and filters out any higher eligible opposite degree. Packed center words exactly deduplicate all remaining flagged forms. There are 4,526,055 raw choices, 1,031,511 excluded raw forms, and 2,320,706 distinct retained classes. A separate integer generating-function recurrence verifies all rooted branch inventory sizes, and the exact packed-key storage is not a probabilistic hash test.

The directed-spine bound produced 2,295,097 certificates at host size at most 26, of which 2,173,552 already have bound at most 25. That computation uses the written median-order spine/branch theorem and primary branch bounds audited in PRIOR.md. Recursive use is limited to strictly smaller branches of order at most 11, rather than assuming any smaller full Sumner result. Exact selected spine histogram at orders 16 through 32:
```
1,15,431,4663,26664,110845,290166,574129,668433,498205,121545,18594,6498,362,143,9,3
```
These are particular certificate bounds, not claimed optimum host sizes.

## Complete six-block closure

Every one of the 25,609 remaining representatives with directed-spine upper bound greater than 26 has a fixed connected core in a consecutive maximum-forward median block of order 3–6. The proof in CORE-PROOF.md explains why the induced ordered block is itself maximum forward, and why enough candidate seats remain in two exterior blocks with lengths fixed independently of the actual pattern. The orientation-free interval matching in PRUNING.md is only a necessary pruning test, never used to infer success.

The exact checker independently generates the entire sets of ordered block models by two methods (subset DP and literal permutation maximality), compares full words and not just counts, then independently checks the chosen receipts with exterior earliest-deadline resource tests and literal injections. It verifies 140,916 tree/model pairs with no missed class. The 25,609 extra 26-host certificates decompose by core size and block length:

| Core : block | Count |
|---:|---:|
|3 : 4|16,309|
|4 : 4|8,447|
|4 : 5|19|
|4 : 6|49|
|5 : 5|533|
|5 : 6|211|
|6 : 6|41|

The sorted exact certificate SHA-256 is `8dfc3ff2e74ad002803bb2b77a09b0383450e40afe3e1ee42418b03e9a80ead4`. Addition of 25,609 to 2,295,097 accounts for the entire census, without sampling high-order tournaments.

## Replay and lineage

Run `node --max-old-space-size=768 core-check.js`. Node v24.22.3 was used. The replay log records two consecutive objects on stdout; progress reports are on stderr. Run `node join-check.js` to check the relationships and receipt digest in that frozen record, or against equivalent newly captured log bytes. `sha256sum -c SHA256SUMS` checks the source archive. The higher-degree count is from the [separate max-degree≥3 proof](../sumner-order14-degree-three/PROOF.md), original archive SHA-256 `bf6c1886f99ecdea7c950bd2f5aeb5531fba8df5a7ca868907df504ceacd164d`. It is a dependency only for the combined total, not for strict degree two.
