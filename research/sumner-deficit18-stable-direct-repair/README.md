# Noncircular median certificates: exact host cap through order 11

For every oriented tree of each order b=2,…,11, every tournament on 2b−2 vertices contains it. The two-vertex base holds because every pair has an arc and its tree orientation can be matched to the two endpoints; the one-vertex cap is 1.

For each b≥3, replay the previous exact mask generator on every unsigned skeleton and all its orientation masks up to global reversal (one edge fixed). The generator builds rooted unordered child multisets, then uses the invariant one- or two-center case; in the edge-center case both sides have equal rooted height. Duplicate residual orientation keys are merged only by exact signed center code with reversal. The first test is a directed path in a fixed consecutive block of a median order; both exterior lanes' disjoint branch jobs are checked with their respective depth penalties and branch caps. Off-core jobs are always strictly smaller than b. The second test receives every distinct failure, checks every directed path again, and searches actual median patterns through width six at the requested host. Its model generator is independently cross-checked by exact score enumeration, and for each positive adaptive certificate the verifier recomputes the literal injection, the true off-core components and attachment directions, and both actual signed-prefix queues. A common width split is fixed before seeing the median core pattern; only the core injection may depend on it.

The replay disables all analytic shortcuts at the target order, using a sentinel 1000 only to trigger direct search (never sufficient at any target ≤20). For smaller orders it retains just the already established uniform number and, if available, improves it via a recursive directed path whose jobs are strictly smaller again. The mask stage likewise uses only proper-component caps 1 or 2b−2. Both stages reject any non-decreasing job order. Thus none assumes the theorem it proves, no prior cap/shape shortcut is needed, and the conclusion is a source for the order-11/20 dependency rather than inherited from that dependency.

| Order | Skeletons | Sign masks up to reversal per skeleton sum | Exact residue after masks | Recursive direct | Adaptive | Adaptive checks |
|---:|---:|---:|---:|---:|---:|---:|
|3|1|2|0|0|0|0|
|4|2|8|0|0|0|0|
|5|3|24|0|0|0|0|
|6|6|96|0|0|0|0|
|7|11|352|0|0|0|0|
|8|23|1,472|16|13|3|12|
|9|47|6,016|167|111|56|206|
|10|106|27,136|923|605|318|1,795|
|11|235|120,320|5,472|3,816|1,656|8,271|

At b=11 the adaptive widths 3/4/5/6 occur 171/1416/57/12 times. All rows have zero open. The unrevised earlier refine source has a starter[11]=20; treating its original top-level return as an actual host-20 certificate would be circular. This wrapper patches precisely the controlling two functions and refuses incorrect source hashes.

Sources are verbatim from #234 head f7440b61e7d55846d5f6d9676dc6cb567ea99813, `research/sumner-deficit17-order28-high-inward/{mask-cap.js,refine-cap.js}`. With the three JS files together run `sha256sum -c SOURCE.sha256 && node --jitless replay-cap.js`. Exact wrapper and pinned source bytes were tested together on Nibbles Node v24.21.0 using a read-only in-memory file adapter, after an independent direct source-patched run; see REPLAY.log for observed marker and exit. No network use by the replay, no remote changes, no Lean/full conjecture/priority claim.
