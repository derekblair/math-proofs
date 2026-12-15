# The two-zero-line pure order-65 residual profile is excluded

This is the conditional (30,26,78) no-clean residual, for the pure line counts (2,24,0,0) alone. The moment roster has two necessary cubic-type signatures. Both exact replays, split-path and literal DFS, agree and exclude every ordinary skeleton before any deficient-slot matching. Both finish without a cap.

This port of the order-63 corrected positive-only method changes the parameters explicitly: 18 cubic plus-points, 12 deficient plus-points, and 26 minus labels. Each zero radius allowance is the sum of its points' deficient-neighbor counts minus five, i.e. add one to the earlier per-zero allowance. The lower bound for the number of deficient plus vertices in the actual radius-four ball around a cubic point of deficiency count d is 13−2d, since its ball has 31−2d plus points and there are only 18 cubic ones. The upper bound remains 12. At a positive point, after exact zero-pair routing all unassigned c1 neighbors are zero-free; apply the necessity envelope to positive points only. No envelope giving zero-free-only neighbor candidates is used at a zero-free point.

Use the described zero-overlap graph enumeration, typed bags, ordinary c1 demands, exact C4/C6/C8 checks from old short paths, and exact C16 checks by inserting fresh two-edge paths over old length-14 paths. The two bounded oracle outputs agree: row0 has 11 visible route nodes and 7,391 ordinary nodes; row1 has 1 and 96. Neither admits an ordinary graph.

Replay with node pure65-visible-ordinary.js 0 0 and 0 1, then the cold variant. The provided roster also includes other profiles for future work, but this archive certifies only profile index 0. This does not resolve (30,26,78), the full no-clean branch or order 65. No Lean claim.
