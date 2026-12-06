# Matching-four upper proof: verified case pilots

These are further checkpoints in the [matching-four upper proof](MATCHING4-PAIRED-STOCK.md). All graph statements use actual finite simple graphs, strong edges and host degree. The proof does not assume that every ambient edge belongs to the strong clique.

- Hairy support: `Hairy4Rigid.three_petals_no_cross` uses two actual eight-cycles to rule out cross-leaf adjacency from a petal when its leaf has at least three exterior neighbors. All such petals must then hit each other core. `hairy4_upper` combines the resulting row budgets with maximum matching to prove the stronger upper bound `4Δ−6` for every `Δ≥6` on that support.
- Support chart 286 at cap six: `forced286Upper` verifies the checked singleton contact domain and its forced-bridge witnesses, and transports the clique-stock cap to actual edges.
- Support charts 2621 and 1821 at cap six: the typed programs verify both routes. Chart 2621 uses active-contact splits, paired stock and one single-occurrence charge. Chart 1821 uses a direct integer dual.
- Regular charts: `regular_scope_upper` transports paired-stock certificates computed at cap 6, 7 or 8; the cap-8 case implies all larger caps. `regular_row_too_large` rules out an incompatible degree cap. The batch checks 24 consecutive charts at each of the three base caps.

From this directory, with the same pinned Lean and Mathlib as [the earlier pilots](MATCHING4-LEAN-PILOTS.md):

```sh
bash matching-support/replay-four-case-pilots-lean.sh hairy
bash matching-support/replay-four-case-pilots-lean.sh cases
```

Append `--emit` for the exact composed source. These checks cover the stated cases, not all support seeds or every ambient chart. The complete matching-four upper bound still relies on the independently checked paper and exact replay. Separate-module compilation was not tested.
