# All strict opposite-degree-three order-14 orientations are 25-unavoidable

Every orientation of a 14-vertex tree whose maximum opposite leaf-parent degree is exactly 3 embeds in every tournament on 25 vertices. An eligible leaf with parent p has opposite degree equal to the number of neighbors of p opposite the sign of that leaf edge. The exact population modulo global reversal and isomorphism is 934,541.

1. The inherited exhaustive census, unconditional smaller branch bounds and directed-spine proof certify 891,682 at host bound at most 25.
2. The complete fixed central-core pass on the other 42,859 certifies 42,825 in blocks through length six, cross-checking 417,143 tree/model pairs. It retains only 34 exact residual keys and old upper bounds, not large histories. Both independent ordered atlases are compared by the entire ordered arc words.
3. All 34 are independently decoded, checking canonicality, degree, order, and complete residual digest. Pattern-dependent connected cores with actual feedback and optional rotation Hall on blocks through length six certify 26 (2,054 independent tree/model comparisons). Then h=7 certifies seven of the exact eight remaining (9,401 comparisons, i.e. 1,343 each). The two known 25-host literals are contained in these seven and not counted separately.
4. One literal remains, solved by the universal argument in STRUCTURAL.md for the actual mixed four-spoke windmill. The standalone structural script recognizes that specific key and checks the arithmetic. The exact join verifies it is the only remaining key, not a negative embedding conclusion.

Proof dependencies: the strict-d3 26 archive SHA-256 bf6c1886f99ecdea7c950bd2f5aeb5531fba8df5a7ca868907df504ceacd164d supplies BASELINE.md, PRIOR.md, CORE-PROOF.md, PRUNING.md (complete rooted census, unconditional branch bounds, recursive directed-spine proof, and fixed connected-core block and pruning theorems). The actual-feedback calculation is in FEEDBACK.md in the complete 26-host archive SHA-256 08e0ed33f5ad17379ac83c788179a0696d9a1c3df6702cfb6f3717ae76ec66a8. Broadening the recursive branch minimum cutoff through size 11 in stage2 is valid because recursion is strictly descending and the same unconditional branch-seat and spine proofs apply. The optional rotation-Hall gain is proved in the included ROTATION-HALL.md. Neither a smaller order-13 Sumner assumption nor the already-known two literals are assumptions of this replay.

Replay (Node v24.22.3):
- `sha256sum -c SHA256SUMS`.
- `node --max-old-space-size=768 stage1.js > fresh1.json`; exact parsed JSON matches STAGE1.json. Progress is stderr.
- `HALL1=1 HALL6=1 RUN7=1 node --max-old-space-size=768 stage2.js > fresh2.log`; compare parsed JSON after FEEDBACK6 and FEEDBACK7 with their archived counterparts.
- `node structural-check.js`, `node rotation-control.js`, and `node join-check.js`; compare stdout with their named logs. The join is not a substitute for recomputing stage1 and stage2.

This is a written proof plus exact finite computations, not an end-to-end Lean formalization or a publication priority claim. The strict degree-two sector is separate.
