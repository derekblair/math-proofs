# The sharp C₁₆ threshold reaches degree cap 42

The exact maximum is 15Δ−105 for every Δ≥42. Hairy K₁₅ attains it. The paper reduction and weighted catalogue are the same as [the cap-43 proof](CAP43.md). The extra rows at cap 42 are all matching size 15 with q=2 through 11. They close by adding the even and odd path contact checks previously used for C₁₂ and C₁₄.

For each heavy-core type take the largest remaining total omission budget across the relevant arithmetic rows. Enumerate every sorted light-row deficit on the 15 secondary columns. First test a pure alternating C₁₆ on eight light rows, using lower bounds 15−d_x−d_z for consecutive common secondary sets. Next exhaust the heavy-secondary columns against the per-row remaining budgets. For an even-weight heavy path of weight w=2,4,6,8,10,12, put s=(14−w)/2, and use s light rows for an outside path of length 2s+2 through the endpoint matched secondaries. For an odd-weight heavy path of weight w=1,3,5,7,9,11, put s=(15−w)/2. One direct selected L–L edge then gives length 2s+1. If this would close C₁₆, that selected L–L edge is absent and counted once against the shared remaining budget. Common-secondary lower bounds use the exact fixed heavy masks and the unspent deficit on the other columns, excluding the two endpoint secondaries. The complete heavy masks also refine the pure alternating cycle check.

The replay covered 59,957 grouped core/deficit combinations, with 6,384 using the contact search. Its 113,880 nodes accepted zero compatible assignments. No additional exceptional proof is needed. The upper bound is paper and exact replay.

## Replay and scope

Run `node replay.cjs`. The exact checks close the upper bound; the [hairy K₁₅ lower witness](C16HairyFifteenWitness.lean) separately passes pinned Lean. The generic weighted-cycle argument proves maximal-core rigidity without enumeration in [the large-degree proof](https://github.com/derekblair/math-proofs/blob/e569498f949a16f8aaea8a3e601327a0369bbd9a/research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/README.md); the stronger degree-42 threshold still uses the finite exact contact proof. No claim of optimal threshold or priority.
