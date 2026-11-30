# Exact universal tournament order for all oriented 14-vertex trees

**Theorem.** Every tournament on 26 vertices contains every oriented tree on 14 vertices. The number 26 is best possible. The upper proof is a written median-order/Hall reduction plus exhaustive exact finite checks, not an end-to-end Lean proof. No prior finite Sumner claim is assumed, and no priority claim is made.

For the upper bound we partition the 5,300,255 orientation-isomorphism classes modulo global reversal by the maximum opposite degree of a leaf parent. This statistic is the maximum, over leaves x, of the number of arcs at its parent directed opposite to x's attaching arc.

| Maximum opposite degree | Classes | Certificate packet |
|---:|---:|---|
| ≥4 | 269,381 | Order-14 degree-four bundle, all already at 25 |
| 3 | 934,541 | Order-14 exact degree-three bundle, all at 26 |
| 2 | 2,320,706 | Order-14 exact degree-two bundle, all at 26 |
| 1 | 1,709,516 | This packet, all at 26 |
| 0 | 66,111 | This packet, all at 26 |

The earlier three exact packets are dependencies of the full theorem and their SHA-256 values are named in DEPS.md. This packet independently recounts the entire corpus by a rooted-tree coefficient formula, center dissymmetry, and reversal Burnside; on the low part it uses exhaustive grouped-leaf orientation generation and obtains the same difference 1,775,627. The separate generator uses all 3,159 possible underlying trees and fixes one common leaf sign to quotient reversal, then deduplicates by exact packed rooted center words. See LOW-ROSTER.md for complete exhaustiveness and independence arguments. The separate broad equation is 5,300,255 = 3,524,628 + 1,775,627.

## Every low-degree orientation has an upper certificate

The primary branch bounds and proof lineage are audited in PRIOR.md. For the low corpus of 1,775,627 classes, the directed-spine median-order test certifies 1,767,871 at 26. For all of the 7,756 exceptions it is only a particular method that fails, not the underlying embedding. Next put a connected core into a fixed contiguous interval of a global median order, with the outer split chosen independently of the actual ordered pattern. The block itself must be maximum-forward in the order it inherits. For the whole exact model sets up to h=6, the replay verifies 7,747 additional tree certificates (89,085 separate literal core-pattern checks). The model enumerators independently compare complete ordered arc words, and the resource auditor traverses components and uses earliest deadlines rather than copying the finder; see CORE-PROOF.md and PRUNING.md.

Only nine explicit packed-class keys remain at that point. The last-nine.js replay rechecks their exact census SHA and treats all of them:
- Four fixed connected-core certificates at h=7, each verified against all 1,343 exact ordered median patterns. The set itself is independently reproduced by literal permutation-score inversion masks.
- Four certificates at h=4,5,6 using pattern-dependent core choice with the same externally fixed block split, and subtraction of the actual suitable central neighbors before placing outer branches. Those are independently checked in 4+17+108+108 patterns. Proof of this extension is in FEEDBACK.md.
- One exact literal (packed key 1882725390040) has the no-tail Hall form in HALL-NO-TAIL.md: four centers, three with two private outward leaves and one with three, all pointing to a common sink. The general theorem gives a bound of 24 for this last tree. The literal shape and integer conditions are checked.

The total for the low part is 1,767,871+7,747+8+1=1,775,627. Thus no degree class, tree orientation, or permitted ordered central pattern is left uncovered. Taking an induced 24- or 25-vertex subset when necessary lifts those stronger bounds to the common 26-host statement. Global arc reversal preserves unavoidability because reverse the whole tournament before applying the theorem.

For the lower bound, take the cyclic tournament on residues modulo 25 with i→j when the positive residue of j−i lies in {1,…,12}. Each vertex has exactly 12 outgoing neighbors, so it avoids the out-star with 13 leaves. The sharp worst-case host order is therefore exactly 26. The lower bound is [verified in Lean](../sumner-order14-degree-two/sharp/README.md); see [the Lean kernel roadmap](lean/PLAN.md) for verified reusable upper-bound ingredients and what remains unformalized.

## Replay and limits

Run `node --max-old-space-size=768 low-core-check.js`, `node --max-old-space-size=768 last-nine.js`, and `node count-all.js`. Node v24.22.3 was used; the main script emits progress on stderr and exact JSON on stdout. `node join-check.js` cross-checks the frozen metrics, keys, complete literal residual SHA, and exact corpus partition. Source manifests can be checked via `sha256sum -c SHA256SUMS`; each earlier bundle is checked separately. A replay of the two low scripts never assumes a theorem at order 13. The proof does not address larger orders; the literature context in REFERENCES.md distinguishes this result from unverified external finite claims.
