# Concentrated one-parent high-path endpoints

This is a separate exact refinement of the published-roster eligibility gate for the support-29 degree profile (9,9,10,10,8^25), not a full Erdős #151 result. Definitions, atlas, typed word order, exact projected rows, forced spare inequality, and old replay are from the unchanged forced-spare ledger packet, manifest SHA 1196f020f665d21b58ab51ddc610d8779238f4e84a80bfdc6bebc7b4dbd7d586. Its REPLAY.log SHA is 479a5ea54c0bc8a9c743a092c601b2984e54e9fddaa9ad4ca5acef8328e62bf3.

Let q_e count ordinary high-bearing centers with unique exceptional high parent e, Q=sum q_e, and R count ordinary high-bearing centers with no exceptional high parent. In the graph formed by high edges among ordinary vertices, Q vertices have degree one and R vertices have degree two; all other vertices have degree zero. Each non-singleton component is therefore a path with two Q endpoints or a cycle of R vertices. For any fixed e, the q_e endpoints of label e can meet at most Q−q_e other-label endpoints. Consequently at least max(0,q_e−Q/2) of the Q/2 paths have both endpoints of label e. These paths cannot be one edge: two ordinary endpoints high-adjacent to one another with the same high parent e would have adjacent high slots (one endpoint and e) at either ordinary end. Thus each such path uses at least one distinct R interior. It follows that

```text
Q/2+R ≥ max(Q/2, max_e q_e).
```

The already-sealed exact projected-row gate reserves the p_CD paired seats first, then assigns remaining pairs of ordinary high slots across possible exceptional nonedges. For each exact integer allocation, its unmatched seat counts are the q_e. Instead of minimizing Q and throwing away all R information, minimize max(Q/2,max_e q_e) over the very same relaxed allocations, then add the forced-spare count. This quantity is a lower bound on the actual Q/2+R+s, as actual seat allocations are among those included. All profiles of odd total residual seats are impossible; all pair options remove two. The code evaluates this modified optimum by grouped integer assignments and by independent memoized removal of any allowable single pair, including the option of no further pairing. Full projected-row sets and allowed shape sets agree across the two modes. All geometric/ledger conditions of the previous packet remain unchanged.

## Direct check of 122330 after its old P3 restriction

Word 122330 has AB low, A–C/A–D mid, B–C/B–D high, and CD absent. A's AB witness signature is 33, its unique degree-nine h2/l3 chart. Its two non-AB low edges go to ordinary vertices and each witnesses both of A's highs. They are forced spares, because A's edges to C,D are mid. A's two highs go to ordinary vertices, and each such vertex has unique exceptional parent A: A is adjacent to every other exception so none of them can be a second independent high parent. Thus q_A≥2 and s≥2. In the previous exact gate the only reciprocal P_CD shape for 122330 was P3 (d=2); x=2 and k=1. Therefore x+d−k=3, but Q/2+R+s≥q_A+s≥4. Contradiction. The other new full exclusion, 002323, uses the exact coupled projected-row replay and has no separate direct chart proof claimed here.

## Exact overlap and replay

Relative to the prior sealed ledger, the two newly excluded words are **002323 and 122330**. Four other words have strictly smaller shape sets: 002030, 200230, 202030, 222330. Every other set is identical. Against the 112-word input, the total partition is 4 prior shared-witness exclusions, 24 ledger exclusions, 38 shape-restricted, and 46 unchanged, not layered with independent worker receipts. The proof is mathematical with a finite replay, not end-to-end Lean.

Run in Bash. For the optional exact old/new delta, supply the old receipt path from its immutable packet:

```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
node control.js roster.csv | diff -u REPLAY.log -
printf '%s  %s\n' 479a5ea54c0bc8a9c743a092c601b2984e54e9fddaa9ad4ca5acef8328e62bf3 "$OLD_LOG" | sha256sum -c
node compare.js "$OLD_LOG" REPLAY.log | diff -u DELTA.log -
```
