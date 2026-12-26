# Deficit-17 finite high-inward and structural tail closures

These are two finite supplements to the [positive descent](../sumner-deficit17-positive-five-down/proof.md), not a closure of any whole finite tier.

* [Lone B16 at tree order 29](HIGH-INWARD-29.md): the exact order-16/31 cap and a protected low-score argument embed every such marked signed tree in every 55-vertex tournament. The proof does not assume a stronger external B16 cap.
* The high-branch-count structural tail is the part that failed the pinned right-side center/forward-arm tests with additional outward spend t≥8 and at least d−6 nonsingleton inward branches, where d=n−17 and incoming excess e=15−t. Since each such branch spends at least one excess unit, e≥q and therefore t≤15−q. The code independently generates the retained signed outward words (counts 3, 15, 143 for t=8,9,10), enumerates all inward signed multisets of total excess e at that q cutoff, fills all remaining branch slots with singleton jobs, and verifies actual median-order certificates at each finite host. The reserved outward singleton is included in every target.

| Tree order | Actual host | Raw marked tail words | Literal pattern checks | Left open |
|---:|---:|---:|---:|---:|
| 28 | 53 | 2,364 | 4,764 | 0 |
| 29 | 55 | 255 | 510 | 0 |
| 30 | 57 | 24 | 48 | 0 |

The tail counts are raw signed canonical words, not claimed to be new strict global reversal orbits. The high-inward result at 29 and the tail computation do not cover the zero-inward-excess lane, every other structural word, or unrestricted Sumner. These are not end-to-end Lean proofs and do not assert priority.

Run on Node.js 24, with the bundled child generator capped at 512 MiB:
```sh
sha256sum -c SOURCE.sha256
cat highq-tail.1.js.txt highq-tail.2.js.txt > highq-tail.js
node highq-tail.js > cold.log
cmp cold.log highq-tail.log
```
