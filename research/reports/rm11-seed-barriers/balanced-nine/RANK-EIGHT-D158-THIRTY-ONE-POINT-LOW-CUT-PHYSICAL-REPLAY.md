# Thirteen more low-cut scopes fail physical replay

For the 31-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the physical replay excludes 13 new scopes at minimum cuts eight and
nine. Together with the [nine prior paired moment exclusions](RANK-EIGHT-D158-THIRTY-ONE-POINT-PAIRED-RADICAL-MOMENTS.md),
22 of the 60 rank-six and rank-seven chart/correction scopes are
excluded. The replay also independently checks two of the prior
scopes; neither is counted twice. The full conjecture remains open.

For the rank-seven minimum-eight chart (centered weight 85),
the admissible correction counts are 3, 5, 7, 9 and 11. The first
four are now excluded. Eleven corrections remain unresolved here.

| Corrections | Partition | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- |
| 3 | Unsharded, prior closure | 147 | 0 | 0 |
| 5 | Unsharded | 126,755 | 6 | 0 |
| 7 | Unsharded | 38,096,455 | 47 | 0 |
| 9 | All eight residues | 2,289,567,675 | 1,009 | 0 |

The two-way split checks the signed Walsh palette, quadratic rank,
pin signs and necessary capacity, then the opposite-side mean
conditions in the designated minimum-cut branch. The number of
zero-centered corrections is at most both the local count and the
unused global budget, so the effective bound is the minimum of
those two integers. The suffix tables accommodate that bound even
for six corrections. Each completed case has a terminal check of
candidate, quotient and mean counts, with no surviving mean result.
The 13 new cases account for 2,851 physical mean tests. These are
not counts of distinct orbits across residues. Several cases closed
earlier in the pipeline and therefore had no mean-solver call.

An independent local check for three and five corrections enumerates
the first selected sites directly and forces the last site by the
required XOR. At five corrections it checks 2,066,925 supports and
8,707,335 sign assignments, with 420 raw pins. It yields the same
two **canonical signed orbit keys** as the split search, not merely
the same number of keys. Both mean replays return zero survivors.

Concatenate [part 0](min89-packed-replay-part-00) and
[part 1](min89-packed-replay-part-01), decode with base64, and
verify the compressed SHA-256
**35218892a289d491a8d553138da276fbddf50d8c42708d793d6e75847be0133e**.
Extract into a fresh directory. Run replay-cut-cases.sh for the
local cross-checks and ledger audit, or replay-cut-cases.sh full
to recompute the included physical records. Neither the search
nor the global reduction has been verified end-to-end in Lean.
