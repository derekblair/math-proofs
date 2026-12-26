# No rank-nine ten-site group can hold all eleven corrections

At half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the [rank-nine low-pair ten-site reduction](D160-W11-RANK-NINE-FORCES-LOW-PAIR-TEN-CUT.md) now excludes placing all eleven corrections in the small chart. It also excludes three charts with fewer local corrections. These are exact computational necessities, not a Lean proof or closure of rank nine.

The five remaining count-eleven signed groups, after the separately checked [weight-71](D160-W11-TEN-CUT-SIGNED-AFFINE-ORBITS.md) and [weight-89 signed radical](D160-W11-TEN-CUT-SIGNED-RADICAL-HALVES.md) cases and the earlier direct bank, have zero opposite completions. Eleven local corrections use all corrections, so no pair remains. The replay covers:

| Local corrections | Centered weight | Signed normalized extras | Opposite budgets by pair count | Distinct signed mean tests |
|---:|---:|---|---|---:|
| 11 | 77 | 14+, 112+ | 4,598 | 783 |
| 11 | 83 | 28−, 124− | 8,261 | 2,312 |
| 11 | 83 | 31−, 103− | 4,891 | 723 |
| 11 | 83 | 56+, 88+ | 154 | 51 |
| 11 | 89 | 62+, 94+ | 0 | 0 |
| 10 | 86 | 28+, 124+ | 738 and 217 | 251 |
| 10 | 86 | 62−, 94+ | 1,220 and 0 | 1,220 without signed-orbit reduction |
| 9 | 77 | 14+, 112+ | 519 and 714 | 250 |

The same-chart weight-77 control disables the negative-subset orbit step but retains the two other signed quotients. It tests the same 783 signed representatives and again returns zero; the outer node count is 17,300,512 instead of 1,282,778. This is a node reduction for this exact chart, not a new asymptotic bound.

For the weight-86 row with extras 62 and 94 an independent Walsh calculation allows exactly one or three positive placements at the selected peak. The raw driver splits the first quota modulo 2 and the second modulo 6, after its original coordinate quotient. All eight disjoint residues terminate with zero means in both pair counts.

The [exact bundle](w11-ten-all-local-eleven-1642.tar.gz.b64) contains both C++20 searches, the ledger check, and independent verification of each signed map. Decode and unpack it, then run `bash replay.sh`. Only terminal zero rows are used. Across the 54 signed ten-site groups, four remain for rank nine: count eight, weight 74, 63+, 71−; count ten with that same weight and extras; count ten, weight 80, 62−, 94−; and count ten, weight 86, 56−, 88−. The other correction ranks are not resolved here.
