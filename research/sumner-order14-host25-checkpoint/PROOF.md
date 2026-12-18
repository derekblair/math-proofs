# Exact 25-host checkpoint for order-14 maximum leaf-parent opposite degree at most one

This is a scoped classification checkpoint, not the full 25-host classification. It uses the same complete low corpus as the independent all-order-14-at-26 proof. There are 66,111 classes of maximum degree zero and 1,709,516 of maximum degree one, modulo oriented isomorphism and global reversal. “Degree” in this count means maximum number of arcs at a leaf's parent pointing opposite to that leaf's attaching arc, not maximum outdegree.

Under the verified direct, path/branch and fixed median-block certificates used here:
- 65,826 of 66,111 degree-zero classes are 25-unavoidable;
- 1,709,387 of 1,709,516 degree-one classes are 25-unavoidable;
- the single pure in-/out-star class requires 26 (regular cyclic 25-host lower bound);
- 284 degree-zero and 129 degree-one nonstar classes remain outside this certificate test. None of those 413 is asserted to require 26.

This certifies 1,775,213 of the 1,775,627 low-degree classes at 25. Combined with the disjoint earlier degree≥4 complete upper bound of 269,381 classes, and earlier directed-spine certified counts 2,173,552 at strict degree two and 891,682 at strict degree three, it gives at least 5,109,828 of all 5,300,255 order-14 classes at 25, without counting any newer sample improvements. This expression does not assert that the other classes are obstructions. The separate already verified all-26 theorem is unchanged.

## Scope and exact source

The grouped leaf-sign enumeration and exact center-code equivalence are in [LOW-ROSTER.md](../sumner-order14-complete/LOW-ROSTER.md). The direct branch bounds are in [PRIOR.md](../sumner-order14-complete/PRIOR.md) and the median ordered-block proof, including independent finite pattern enumeration, exterior scheduling, and interval-based pruning, is in [CORE-PROOF.md](../sumner-order14-complete/CORE-PROOF.md). Whole-tree shape bounds supplement that routine:
- published small-leaf, path and bi-arborescence upper bounds;
- no-tail or directed-tail heterogeneous Hall windmills, including the conservative no-tail zero-spoke bound in DIRECT.md;
- the elementary near-star exclusion at one-sided degree ≥12, except the pure star.

Direct/spine certificates leave 105,355 nonstar instances. The exact block solver tests every one of these at host 25 for a **fixed** connected core and fixed contiguous median block of order at most six. Both ordered-model generators agree by complete arc words; successful core assignments are rechecked by literal injections and deadline accounting. This closes 104,942 more and makes 1,379,688 exact tree/model comparisons. Its stream digest is 26bff8f1970d1b2b8fe69a26d3ad73922309b0f6c9e93d66ced3a30634380bde; the 413 nonstar misses have separate exact stream digest 3ab2b9e445df68400ba363ee6971c30ada3b532e83eac06e37bb3a0374d2848b. Digests are over each record's compact JSON plus newline in deterministic generation order. They do not replace replay.

The source never retains the large pre-block residual roster in memory: it checks a nonstar with a failed spine bound immediately, retains only aggregates and the first 160 complete literal misses, and hashes the entire exact census stream. An earlier non-streaming attempt hit a heap limit before completion and is not used as evidence. The complete streaming run used one worker with Node v24.22.3 and the 768 MiB old-space cap. Its exact full stdout including literal fixtures is in the compressed replay member. Progress goes to stderr.

The 160-literal fixture scout does not provide universal embeddings. It contains independently verified embeddings in thirteen explicit sample 25-tournaments, for 2,080 literal embeddings (max 340 search nodes; no negative or timeout). This makes each of those concrete hosts a verified non-obstruction for those particular sample trees, not all tournaments. No novelty, full classification or new Lean assertion.

## Later independently audited literal improvements

Of the first 160 scoped misses, 131 have exact universal 25-host certificates from the cases described in SAMPLE.md, and nine distinct remaining literals are handled by SINK4.md. The checked join verifies that no correction overlaps the first pass. This brings the low-degree total to 1,775,353, and our conservative disjoint aggregate to **at least 5,109,968** of (5,300,255) order-14 classes at host 25. The 190,286 unclassified nonstar classes are not obstructions. The directed-star counterexample at host 25 is formally checked in the earlier order-14 packet. The full 26-host upper result remains unchanged.

## Replay

Run `node --max-old-space-size=768 low25.js` and compare parsed JSON with `base64 -d LOW25-REPLAY.json.gz.b64 | gzip -dc` after normalizing whitespace. The standalone fixture check is `node fixture25.js`, yielding the recorded bound in FIXTURE-REPLAY.log. Use `sha256sum -c SHA256SUMS` for the source and data.
